#!/usr/bin/env python3
"""Compare checked MPEG-4 recode commands with an independently run, same-host FFmpeg 8.1.1."""
import argparse
from collections import Counter
from contextlib import nullcontext
import errno
import json
import os
from pathlib import Path
import platform
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from recode.stock_check import COLUMNS, RELEASE, REVISION, command, compare_observation, make_source, media, record, same
from remux.check import good, run

LENGTHS = (1, 2, 3, 4, 29)
CASES = {**{f"natural-{n}": (n, None) for n in LENGTHS},
         **{f"cap-{limit}": (29, limit) for limit in (0, 1, 2, 3, 4, 12, 32)}}
TRACE_VARS = ("VIVE_RECODE_TRACE", "VIVE_ENCODE_TRACE", "VIVE_TRANSCODE_TRACE")


def invoke(exe, src, dst, limit):
    opts = ["-v", "error", "-y", "-threads:v", "1", "-f", "matroska", "-i", src, "-map", "0:v:0", "-an",
            "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1"]
    if limit is not None:
        opts += ["-frames:v", str(limit)]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("VIVE_RECODE_", "VIVE_ENCODE_", "VIVE_TRANSCODE_"))}
    # Only the diagnostic binary may print hooks, even when both receive the same environment.
    env.update(dict.fromkeys(TRACE_VARS, "1"))
    result = good([exe, *opts, "-f", "matroska", dst], env=env)
    return result.stderr.decode()


def check_trace(log, stock, contents, count, eof):
    decoded, attempts, accepted, decoder_drain = [], [], [], []
    receives, writes, totals = [], [], {}
    handles, acquired = set(), Counter()
    pending = None
    retrying = nested = flushed = False
    decoder_again = nested_attempts = completed_nested = trailers = 0
    for text in log.splitlines():
        f = text.split()
        if not f:
            continue
        if f[0] == "VIVE_RECODE_PACKET":
            site, *identity, rc = f[1:]
            rc = int(rc)
            same("traced packet identity width", len(identity), 6)
            assert all(ptr != "(nil)" and int(ptr, 16) != 0 for ptr in identity[:3])
            if site == "read":
                same("new input cannot replace a refused decoder packet", retrying, False)
                pending, nested = identity, False
            else:
                # Shell, data, AVBuffer, PTS, DTS and size must all survive a retry.
                same("decoder submission is the exact pending packet", identity, pending)
                if rc:
                    same("decoder retry reason", rc, -errno.EAGAIN)
                    retrying = True
                    decoder_again += 1
                else:
                    completed_nested += nested
                    pending, retrying, nested = None, False, False
        elif f[0] == "VIVE_RECODE_FRAME":
            site, frame, source_pts, pts, num, den, rc, *planes = f[1:]
            same("three data and three backing pointers", len(planes), 6)
            assert all(ptr != "(nil)" and int(ptr, 16) != 0 for ptr in (frame, *planes))
            identity = (frame, tuple(planes), int(source_pts))
            clock = [int(pts), f"{num}/{den}"]
            if site == "decode":
                decoded.append((identity, clock))
                if flushed:
                    decoder_drain.append(int(source_pts))
            else:
                # Accepted display index identifies the original frame even if a native
                # codec refuses this send. Every retry must keep all three data/backing pairs.
                same("encoder send/retry holds the decoded AVFrame and three backings", identity, decoded[len(accepted)][0])
                same("encoder input PTS and time base", clock, stock["enc_in"][len(accepted)])
                attempts.append(int(rc))
                if int(rc) == 0:
                    accepted.append(clock)
                else:
                    same("encoder retry reason", int(rc), -2)
                    if retrying:
                        nested = True
                        nested_attempts += 1
        elif f[0] == "VIVE_ENCODE_TS":
            (receives if f[1] == "receive" else writes).append(list(map(int, f[2:])))
        elif f[0] in ("VIVE_TRANSCODE", "VIVE_ENCODE"):
            if f[1] == "acquire":
                handle = (f[2], f[3])
                assert handle not in handles, ("duplicate native acquisition", handle)
                handles.add(handle)
                acquired[f[2]] += 1
            elif f[1] == "release":
                handles.remove((f[2], f[3]))
            elif f[1:3] == ["flush", "ok"] and f[0] == "VIVE_TRANSCODE":
                flushed = True
            elif f[1:3] == ["phase", "trailer"]:
                trailers += 1
            elif f[1] == "done":
                totals[f[2]] = int(f[4])

    same("one native input, decoder, encoder, output, frame and two packet shells", dict(acquired),
         {"input": 1, "decoder": 1, "encoder": 1, "output": 1, "frame": 1, "packet": 2})
    same("native handles still in custody", handles, set())
    same("one trailer", trailers, 1)
    same("public bridge scalar outputs", totals, {"frames": count, "packets": count})
    same("checked decoder output count", len(decoded), count)
    same("all encoder admissions", accepted, stock["enc_in"])
    same("decoder source clocks in display order", [clock for _, clock in decoded],
         [[row[0], row[5]] for row in stock["dec"][:count]])
    same("decoded best-effort source PTS", [identity[2] for identity, _ in decoded],
         [row[0] for row in stock["dec"][:count]])
    if eof and count:
        same("natural EOF retained final picture", decoder_drain, [decoded[-1][0][2]])
        same("natural EOF released the pending packet", pending, None)
    same("encoder packet PTS/DTS/duration", [p[:3] for p in receives], [p[:3] for p in stock["enc_out"]])
    sizes = [len(p["data"]) for p in contents[0]["packets"]] if contents else []
    same("encoder packet byte sizes", [p[3] for p in receives], sizes)
    same("pre-mux PTS/DTS/duration/size", [p[:4] for p in writes], stock["mux"])
    same("packet drain flags survive mux handoff", [p[4] for p in receives], [p[4] for p in writes])
    if count:
        assert any(p[4] for p in receives), "delayed encoder packet missing after EOF"
    return dict(same_frame_and_three_backings=count, encoder_send_attempts=len(attempts),
                refused_decoder_sends=decoder_again, encoder_refusals_while_decoder_pending=nested_attempts,
                exact_decoder_retries_after_encoder_refusal=completed_nested, decoder_drain_source_pts=decoder_drain,
                encoder_drain_pts=[p[0] for p in receives if p[4]], encoder_clock_rows=len(receives),
                pre_mux_clock_rows=len(writes), trailers=trailers, unreleased_handles=0)


def compare_file(ffmpeg, ffprobe, name, output, reference, contents, count):
    if not count:
        same(name + " zero-frame output size", output.stat().st_size, reference.stat().st_size)
        for path in (reference, output):
            same(name + " ffprobe rejects the zero-frame Matroska", run([ffprobe, "-v", "error", "-show_streams", path]).returncode, 1)
        return dict(frames=0, empty_container_bytes=output.stat().st_size, ffprobe_exit=1)
    actual = media(ffmpeg, ffprobe, output)
    for i, mode in enumerate(("normal", "+nofillin")):
        compare_observation(name + " " + mode, actual[i], contents[i])
    display = lambda rows: [(f["best_effort_timestamp"], f["pict_type"]) for f in rows]
    same(name + " displayed times/types", display(actual[2]), display(contents[2]))
    same(name + " every decoded Y/U/V byte", actual[3], contents[3])
    same(name + " displayed pictures", len(actual[2]), count)
    return dict(frames=count, compressed_packet_bytes=sum(len(p["data"]) for p in actual[0]["packets"]),
                displayed_yuv_bytes=len(actual[3]))


def qualify(stock, apps, work, revision):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    versions = {p.name: good([p, "-version"]).stdout.decode().splitlines()[0] for p in (ffmpeg, ffprobe)}
    assert all(f"version {RELEASE} " in version for version in versions.values()), versions
    work.mkdir(parents=True, exist_ok=True)
    table = {name: [] for name in COLUMNS}
    sources = {n: make_source(ffmpeg, ffprobe, work, n, table) for n in LENGTHS}
    cases = {}
    observed = {name: [] for name in COLUMNS}
    for name, (n, limit) in CASES.items():
        src, _, source = sources[n]
        count = min(n, limit) if limit is not None else n
        ref, trace = command(ffmpeg, work, name, src, limit, source[0]["streams"][0], False)
        contents = media(ffmpeg, ffprobe, ref) if count else None
        same("stock encoder admissions", len(trace["enc_in"]), count)
        same("stock encoder EOF", trace["encoder_eof"], True)
        checks = []
        for label, exe in apps.items():
            out = work / label
            out.mkdir(exist_ok=True)
            dest = out / (name + ".mkv")
            log = invoke(exe, src, dest, limit)
            (out / (name + ".log")).write_text(log)
            media_result = compare_file(ffmpeg, ffprobe, name, dest, ref, contents, count)
            if label.startswith("diagnostic"):
                custody = check_trace(log, trace, contents, count, limit is None or limit > n)
                checks.append(custody)
            else:
                same("public executable ignores diagnostic switches", "VIVE_" in log, False)
        cases[name] = dict(source_frames=n, limit=limit, **media_result, custody=checks[0])
        for other in checks[1:]:
            same(name + " sanitizer custody", other, checks[0])
        if contents:
            record(observed, name, contents, trace)
    for name in ("natural-29", "cap-32"):
        assert cases[name]["custody"]["exact_decoder_retries_after_encoder_refusal"] > 0, name
    same("whole corpus frames", sum(case["frames"] for case in cases.values()), 90)
    # Keep exactly the fields compared at the checked boundary. FFmpeg may submit
    # input ahead of the checked driver, so its dispatch phase/count are omitted.
    fields = {}
    for table_name in ("streams", "packets", "pictures"):
        columns = COLUMNS[table_name].split()
        kept = [i for i, col in enumerate(columns) if col not in ("frames_sent", "output_phase")]
        fields[table_name] = dict(columns=[columns[i] for i in kept],
                                  rows=[[row[i] for i in kept] for row in observed[table_name]])
    return dict(source_revision=revision, ffmpeg_reference_pin=REVISION, versions=versions,
                host=dict(system=platform.system(), machine=platform.machine()),
                profiles=list(apps), cases=cases, observations=fields, pictures=90)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, required=True, help="directory containing stock ffmpeg and ffprobe 8.1.1")
    p.add_argument("--public", type=Path, required=True)
    p.add_argument("--diagnostic", type=Path, required=True)
    p.add_argument("--public-sanitized", type=Path)
    p.add_argument("--diagnostic-sanitized", type=Path)
    p.add_argument("--source-revision", help="Git revision used to build the checked clients")
    p.add_argument("--work", type=Path, help="keep generated stock inputs, reference outputs and checked traces here")
    p.add_argument("--report", type=Path, help="write a normalized JSON proof without process-local addresses")
    a = p.parse_args()
    if bool(a.public_sanitized) != bool(a.diagnostic_sanitized):
        p.error("supply both --public-sanitized and --diagnostic-sanitized")
    apps = {"public": a.public.resolve(), "diagnostic": a.diagnostic.resolve()}
    if a.public_sanitized:
        apps.update(public_sanitized=a.public_sanitized.resolve(), diagnostic_sanitized=a.diagnostic_sanitized.resolve())
    with nullcontext(a.work) if a.work else tempfile.TemporaryDirectory(prefix="vive-checked-recode-") as tmp:
        result = qualify(a.stock_build.resolve(), apps, Path(tmp).resolve(), a.source_revision)
    if a.report:
        a.report.parent.mkdir(parents=True, exist_ok=True)
        a.report.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(f"{len(apps)} checked profiles each matched {len(result['cases'])} generated stock cases and {result['pictures']} pictures.")


if __name__ == "__main__":
    main()
