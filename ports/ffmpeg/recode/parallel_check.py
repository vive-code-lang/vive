#!/usr/bin/env python3
"""Compare the two-worker recode command with stock FFmpeg and a serial client.

Supply --stock-build, --serial, --public, --diagnostic, and optionally their sanitized
counterparts. --work keeps native logs and media; --report saves the portable measurements.
Use --ffmpeg-build to additionally link the direct caller-result probe.
"""
import argparse
from contextlib import nullcontext
import errno
import json
import os
from pathlib import Path
import platform
import select
import subprocess
import sys
import tempfile
import time

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from encode.check import arguments, compare_observation, observe
from recode.check import CASES, compare_file
from recode.parallel_trace import inspect
from recode.stock_check import media, planes, trace as stock_trace
from reference import RELEASE, REVISION
from remux.check import frames, good, same
from results.encode.bench import CASES as TEXTURES, make_input

TRACE = dict.fromkeys(("VIVE_PARALLEL_TRACE", "VIVE_RECODE_TRACE", "VIVE_ENCODE_TRACE", "VIVE_TRANSCODE_TRACE"), "1")
ACQUIRED = {"input": 1, "decoder": 1, "encoder": 1, "output": 1, "packet": 2, "frame": 3}
TIMEOUT = 15
SOURCE_PACKETS = 8


def environment(extra):
    clean = {k: v for k, v in os.environ.items() if not k.startswith(
        ("VIVE_PARALLEL_", "VIVE_RECODE_", "VIVE_ENCODE_", "VIVE_TRANSCODE_"))}
    return {**clean, **extra}


def command(app, source, dest, limit):
    opts = ["-v", "error", "-y", "-threads:v", "1", "-f", "matroska", "-i", source, "-map", "0:v:0",
            "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1"]
    if limit is not None:
        opts += ["-frames:v", str(limit)]
    return [app, *opts, "-f", "matroska", dest]


def save_log(work, name, data, actual, expected):
    (work / f"{name}.log").write_bytes(data)
    log = data.decode(errors="replace")
    assert actual == expected, (name, actual, expected, log[-2400:])
    assert "Sanitizer:" not in log and "runtime error:" not in log, (name, log[-2400:])
    return log


def invoke(app, source, dest, cap, work, name, *, extra=TRACE, expected=0, stdin=None):
    try:
        result = subprocess.run(command(app, source, dest, cap), input=stdin, capture_output=True,
                                env=environment(extra), timeout=TIMEOUT)
    except subprocess.TimeoutExpired as exc:
        (work / f"{name}.log").write_bytes(exc.stderr or b"")
        raise AssertionError(f"{name}: process and its worker did not terminate") from exc
    return result.stdout, save_log(work, name, result.stderr, result.returncode, expected)


def native_summary(t):
    return dict(workers=t["worker_status"], acquired=t["acquired"], header=t["header"], trailer=t["trailers"],
                decoded=len(t["decoded"]), offered=len(t["offered"]), taken=len(t["taken"]),
                rejected_offers=len(t["refused"]), dropped=len(t["dropped"]), cancelled=t["cancel"],
                observed_full=len(t["full"]), accepted_original_shell_and_three_backings=len(t["accepted"]),
                encoder_attempts=len(t["attempts"]), encoder_again=t["attempts"].count(-2),
                decoder_attempts=t["decoder_attempts"], decoder_again=t["decoder_again"],
                pre_mux_packet_count=len(t["writes"]))


def media_cases(stock, corpus, apps, work):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    cases = {}
    for name, (n, cap) in CASES.items():
        source, ref = corpus / f"source-{n}.mkv", corpus / f"{name}-direct.mkv"
        expected = stock_trace((corpus / f"{name}-direct.log").read_bytes())
        count = n if cap is None else min(n, cap)
        content = media(ffmpeg, ffprobe, ref) if count else None
        observations = {}
        for label, app in apps.items():
            folder = work / label
            dest = folder / f"{name}.mkv"
            _, log = invoke(app, source, dest, cap, folder, name)
            observed = compare_file(ffmpeg, ffprobe, f"{label} {name}", dest, ref, content, count)
            if label.startswith("diagnostic"):
                t = inspect(log, successful=True)
                same("setup and teardown", t["acquired"], ACQUIRED)
                same("decoder display clocks", t["decoder_clocks"], [[x[0], x[5]] for x in expected["dec"][:count]])
                same("encoder display clocks", t["encoder_clocks"], expected["enc_in"])
                same("encoder packet clocks", [r[:3] for r in t["receives"]], [r[:3] for r in expected["enc_out"]])
                same("pre-mux clocks and sizes", [r[:4] for r in t["writes"]], expected["mux"])
                same("encoder packet sizes", [r[3] for r in t["receives"]],
                     [len(p["data"]) for p in content[0]["packets"]] if count else [])
                if count and (cap is None or cap > n):
                    same("last displayed picture drained from decoder", t["decoder_drain"], [expected["dec"][-1][0]])
                if cap == 0:
                    assert "VIVE_TRANSCODE read " not in log, "zero cap read a packet"
                observed.update(native_summary(t))
            else:
                assert "VIVE_" not in log, f"{label} printed test hooks"
            observations[label] = observed
        cases[name] = observations
    return cases


def faults(app, stock, corpus, folder):
    folder.mkdir(exist_ok=True)
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    source = corpus / "source-29.mkv"
    cases = {"full": ("VIVE_PARALLEL_HOLD_CONSUMER", "1"), "cancel-full": ("VIVE_PARALLEL_CANCEL_FULL", "1"),
             "read": ("VIVE_TRANSCODE_FAIL", "read:8"), "write": ("VIVE_ENCODE_FAIL", "write:2"),
             "no-progress": ("VIVE_ENCODE_FAIL", "send_again:1"), "header": ("VIVE_ENCODE_FAIL", "header:1"),
             "flush": ("VIVE_ENCODE_FAIL", "flush:1"), "trailer": ("VIVE_ENCODE_FAIL", "trailer:1"),
             "input-close": ("VIVE_ENCODE_FAIL", "input_close:1"), "output-close": ("VIVE_ENCODE_FAIL", "output_close:1")}
    reports = {}
    for name, (variable, value) in cases.items():
        dest = folder / f"{name}.mkv"
        expected = int(name != "full")
        _, log = invoke(app, source, dest, None, folder, name, extra={**TRACE, variable: value}, expected=expected)
        t = inspect(log, successful=not expected)
        if variable.endswith("_FAIL"):
            assert f"reject {value.split(':')[0]} " in log, (name, "fault did not fire")
        if name == "full":
            assert t["full"], "consumer did not wait for an occupied queue"
        elif name == "cancel-full":
            assert t["full"] and t["cancel"] and t["refused"] == [t["full"][0]], name
            assert t["offered"] and t["dropped"] == t["offered"] and not t["taken"], name
            assert "VIVE_ENCODE flush ok " not in log, name
        elif name == "read":
            same("complete pictures before eighth read refusal", len(t["accepted"]), 7)
            ref = folder / "stock-seven.mkv"
            invoke(ffmpeg, source, ref, 7, folder, "stock-seven", extra={})
            compare_file(ffmpeg, ffprobe, name, dest, ref, media(ffmpeg, ffprobe, ref), 7)
        elif name == "write":
            same("packets committed before second write refused", log.count("VIVE_ENCODE write ok "), 1)
            assert "VIVE_ENCODE flush ok " not in log and t["cancel"], name
        elif name == "no-progress":
            assert not t["accepted"] and not t["writes"], name
        elif name == "header":
            assert not t["header"] and not t["trailers"] and not t["decoded"], name
        if name in ("full", "trailer", "output-close"):
            ref = corpus / "natural-29-direct.mkv"
            compare_file(ffmpeg, ffprobe, name, dest, ref, media(ffmpeg, ffprobe, ref), 29)
        reports[name] = dict(exit=expected, **native_summary(t))
    return reports


def pipe_fixture(ffmpeg, folder):
    y4m, source = folder / "texture.y4m", folder / "texture.mkv"
    make_input(y4m, TEXTURES["medium"])
    header, samples = y4m.read_bytes().split(b"\n", 1)
    assert header.endswith(b"C420jpeg"), header
    y4m.write_bytes(header.removesuffix(b"C420jpeg") + b"C420mpeg2\n" + samples)
    good([ffmpeg, "-v", "error", "-y", *arguments(y4m, source, threads=1)])
    return source


def withheld(app, prefix, source_size, cap, folder):
    """Keep the stdin writer open through exit. For the sink test break only stdout."""
    sink = cap is None
    name = "held-broken-output" if sink else "held-cap"
    dest = "pipe:1" if sink else folder / f"{name}.mkv"
    raw = bytearray()
    sent = reads = 0
    reader_closed = input_finished = False
    partial = b""
    with subprocess.Popen(command(app, "pipe:0", dest, cap), stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE if sink else subprocess.DEVNULL,
                          stderr=subprocess.PIPE, env=environment(TRACE)) as proc:
        writer, trace = proc.stdin.fileno(), proc.stderr.fileno()
        os.set_blocking(writer, False)
        deadline = time.monotonic() + TIMEOUT
        try:
            while proc.poll() is None:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise AssertionError(f"{name}: command still running with its input writer open")
                ready, writable, _ = select.select([trace], [] if input_finished else [writer], [], min(.1, remaining))
                if writer in writable:
                    try:
                        sent += os.write(writer, prefix[sent:sent + 65536])
                        input_finished = sent == len(prefix)
                    except BrokenPipeError:
                        input_finished = True
                if trace in ready:
                    chunk = os.read(trace, 65536)
                    raw.extend(chunk)
                    lines = (partial + chunk).split(b"\n")
                    partial = lines.pop()
                    if sink and not reader_closed:
                        for line in lines:
                            reads += line.startswith(b"VIVE_TRANSCODE read ok ")
                            if line == b"VIVE_PARALLEL io wait" and reads == SOURCE_PACKETS and sent == len(prefix):
                                proc.stdout.close()
                                reader_closed = True
                                break
            os.fstat(writer)  # actual open descriptor after a natural child exit
            raw.extend(proc.stderr.read())
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
                raw.extend(proc.stderr.read())
            (folder / f"{name}.log").write_bytes(raw)
    log = save_log(folder, name, raw, proc.returncode, int(sink))
    receipt = dict(exit=proc.returncode, writer_open_through_exit=True, prefix_bytes=len(prefix),
                   supplied_bytes=sent, complete_source_bytes=source_size, stdout_closed_on_decoder_wait=reader_closed)
    if sink:
        assert reader_closed and sent == len(prefix), name
        t = inspect(log, successful=False)
        matches = [line for line in log.splitlines() if line.startswith("VIVE_ENCODE write error ")]
        assert len(matches) == 1 and int(matches[0].split()[-1]) == -errno.EPIPE, matches
        assert "VIVE_PARALLEL io cancel" in log and t["cancel"] and t["worker_status"] == {"decode": 0, "encode": 0}, name
        assert log.count("VIVE_ENCODE write ok ") > 0 and "VIVE_ENCODE flush ok " not in log, name
        receipt.update(native_summary(t), decoder_reads=reads, io_cancel_callbacks=log.count("VIVE_PARALLEL io cancel"),
                       successful_mux_writes=log.count("VIVE_ENCODE write ok "), mux_error=-errno.EPIPE)
    return receipt, log


def compare_texture(ffmpeg, ffprobe, actual, ref):
    for nofill in (False, True):
        compare_observation("held-cap", observe(ffprobe, actual, nofill), observe(ffprobe, ref, nofill))
    display = lambda p: [(r["best_effort_timestamp"], r["pict_type"]) for r in frames(ffprobe, p)]
    same("held display clocks and types", display(actual), display(ref))
    expected, output = planes(ffmpeg, ref), planes(ffmpeg, actual)
    same("held cap all decoded planes", output, expected)
    same("four complete 320 by 192 YUV420 frames", len(output), 4 * 320 * 192 * 3 // 2)
    return len(output)


def pipes(stock, corpus, texture, apps, work):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    # Stop just before the ninth compressed packet. No EOF or ninth packet reaches the child.
    positions = json.loads(good([ffprobe, "-v", "error", "-select_streams", "v:0", "-show_packets", "-show_entries",
                                 "packet=pos", "-of", "json", texture]).stdout)["packets"]
    size = texture.stat().st_size
    prefix = texture.read_bytes()[:int(positions[SOURCE_PACKETS]["pos"]) - 1]
    assert 0 < len(prefix) < size
    ref = work / "stock-texture-four.mkv"
    invoke(ffmpeg, texture, ref, 4, work, "stock-texture-four", extra={})
    small = (corpus / "source-29.mkv").read_bytes()
    answer, _ = invoke(ffmpeg, "pipe:0", "pipe:1", None, work, "stock-pipe", stdin=small, extra={})
    pipe_ref = work / "stock-pipe.mkv"
    pipe_ref.write_bytes(answer)
    expected = media(ffmpeg, ffprobe, pipe_ref)
    result = {}
    for label, app in apps.items():
        folder = work / label
        output, log = invoke(app, "pipe:0", "pipe:1", None, folder, "pipe", stdin=small)
        if label.startswith("diagnostic"):
            inspect(log, successful=True)
        dest = folder / "pipe.mkv"
        dest.write_bytes(output)
        data = compare_file(ffmpeg, ffprobe, label + " pipe", dest, pipe_ref, expected, 29)
        cap, log = withheld(app, prefix, size, 4, folder)
        if label.startswith("diagnostic"):
            cap.update(native_summary(inspect(log, successful=True)))
        cap["displayed_yuv_bytes"] = compare_texture(ffmpeg, ffprobe, folder / "held-cap.mkv", ref)
        row = dict(pipe_to_pipe=data, held_cap=cap)
        if label.startswith("diagnostic"):
            row["held_sink_failure"], _ = withheld(app, prefix, size, None, folder)
        result[label] = row
    return result


def build_native_probe(libraries, host_source, app, sanitize, probe, exe, cc=None):
    from upstream.avclient import client_link
    flags = ["-std=c11", "-O2", "-pthread", "-DVIVE_PARALLEL_RECODE", "-DVIVE_ENCODE_TESTS",
             "-DVIVE_TRANSCODE_TESTS", "-DVIVE_RECODE_TESTS", "-I", str(host_source),
             "-I", str(libraries), "-I", str((libraries / "src").resolve())]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    host = [host_source / name for name in ("encode/host.c", "transcode/host.c", "recode/host.c",
                                            "recode/parallel.c", "recode/pipe_reader.c", "media_io.c")]
    checked = [app.parent / f"{entry}.o" for entry in
               ("transcode", "encode_mpeg4", "range_luma", "range_chroma", "hflip_row", "parallel_decode", "parallel_encode")]
    checked += list(app.parent.glob("libvive_media_io.a"))
    link = client_link(libraries)
    if cc:
        link[0] = cc
    idx = link.index("ffprobe_g")
    link[idx:idx+1] = [exe, *flags, probe, *host, *checked]
    subprocess.run(link, cwd=libraries, check=True)


def native_results(libraries, host_source, app, sanitize, source, folder):
    exe = folder / "native-probe"
    build_native_probe(libraries, host_source, app, sanitize, PORT / "recode/parallel_native_check.c", exe)
    result = {}
    for name, limit, fault in (("zero", 0, {}), ("four", 4, {}), ("alias", 4, {}), ("write", 29, {"VIVE_ENCODE_FAIL": "write:2"})):
        dest = source if name == "alias" else folder / f"native-{name}.mkv"
        original = source.read_bytes()
        p = subprocess.run([exe, source, dest, str(limit)], capture_output=True, env=environment({**TRACE, **fault}), timeout=TIMEOUT)
        failed = name in ("alias", "write")
        log = save_log(folder, "native-" + name, p.stderr, p.returncode, int(failed))
        t = inspect(log, successful=not failed)
        ok, received, written = p.stdout.decode().strip().split()
        expected = ["0", "dec0de1234567890", "badc0de876543210"] if failed else ["1", f"{limit:016x}", f"{limit:016x}"]
        same("vp_job caller scalars after " + name, [ok, received, written], expected)
        same("input preserved after " + name, source.read_bytes(), original)
        result[name] = dict(exit=p.returncode, caller_frames=received, caller_packets=written, **native_summary(t))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--stock-corpus", type=Path, help="existing stock_check.py --work directory; otherwise generated")
    p.add_argument("--texture", type=Path, help="left-sited Matroska made with the existing medium texture generator")
    for name in ("serial", "public", "diagnostic", "public-sanitized", "diagnostic-sanitized"):
        p.add_argument("--" + name, type=Path, required=name in ("public", "diagnostic"))
    p.add_argument("--ffmpeg-build", type=Path, help="linked libav build for the native result-sentinel probe")
    p.add_argument("--host-source", type=Path, default=PORT, help="matching ports/ffmpeg tree for the native probe")
    p.add_argument("--source-revision", help="Git revision used to build the parallel clients")
    p.add_argument("--work", type=Path)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    stock = args.stock_build.resolve()
    apps = {k: v.resolve() for k, v in (("serial", args.serial), ("public", args.public), ("diagnostic", args.diagnostic),
            ("public-sanitized", args.public_sanitized), ("diagnostic-sanitized", args.diagnostic_sanitized)) if v}
    versions = {name: good([stock / name, "-version"]).stdout.decode().splitlines()[0] for name in ("ffmpeg", "ffprobe")}
    assert all(f"version {RELEASE} " in version for version in versions.values()), versions
    with nullcontext(args.work) if args.work else tempfile.TemporaryDirectory(prefix="vive-parallel-") as tmp:
        work = Path(tmp).resolve()
        work.mkdir(parents=True, exist_ok=True)
        for label in apps:
            (work / label).mkdir(exist_ok=True)
        corpus = args.stock_corpus.resolve() if args.stock_corpus else work / "stock"
        if not args.stock_corpus:
            subprocess.run([sys.executable, PORT / "recode/stock_check.py", "--stock-build", stock, "--work", corpus], check=True)
        texture = args.texture.resolve() if args.texture else pipe_fixture(stock / "ffmpeg", work)
        report = dict(source_revision=args.source_revision, ffmpeg_revision=REVISION,
                      versions=versions, platform=platform.platform(), arms=list(apps))
        report["media"] = media_cases(stock, corpus, apps, work)
        print(f"{len(apps)} clients matched {len(CASES)} stock media cases.", flush=True)
        diagnostics = {label: app for label, app in apps.items() if label.startswith("diagnostic")}
        report["faults"] = {label: faults(app, stock, corpus, work / label / "faults") for label, app in diagnostics.items()}
        report["pipes"] = pipes(stock, corpus, texture, apps, work)
        if args.ffmpeg_build:
            report["native_results"] = {label: native_results(args.ffmpeg_build.resolve(), args.host_source.resolve(),
                 app, "sanitized" in label, corpus / "source-29.mkv", work / label) for label, app in diagnostics.items()}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(f"{len(diagnostics)} diagnostic clients passed queue, sink and retained-writer cancellation checks.")


if __name__ == "__main__":
    main()
