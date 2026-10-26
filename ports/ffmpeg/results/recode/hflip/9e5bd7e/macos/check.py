"""Qualify the filtered two-worker command against a registered stock filter and a plane-coordinate control."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys


def options():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--helpers", type=Path, required=True, help="ports/ffmpeg tree supplying the existing oracle helpers")
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--report", type=Path, required=True, help="media report; the sibling faults.json holds refusal results")
    p.add_argument("--baseline", type=Path, help="unfiltered c2 public executable")
    p.add_argument("--source-revision")
    p.add_argument("--compiler-revision")
    for name in ("public", "diagnostic", "public-sanitized", "diagnostic-sanitized"):
        p.add_argument("--" + name, type=Path)
    return p.parse_args()


if __name__ == "__main__":
    ARGS = options()
    sys.path.insert(0, str(ARGS.helpers.resolve()))
from transcode.hflip_check import reflected
from recode.stock_check import COLUMNS, WIDTH, HEIGHT, REVISION, RELEASE, media, make_source, command as stock_command, trace as stock_trace
from recode.check import CASES, compare_file
from remux.check import good, same


TRACE = dict.fromkeys(("VIVE_PARALLEL_TRACE", "VIVE_TRANSCODE_TRACE", "VIVE_RECODE_TRACE", "VIVE_ENCODE_TRACE"), "1")


def environment(extra):
    current = {k: v for k, v in os.environ.items() if not k.startswith("VIVE_")}
    return {**current, **extra}


def command(app, source, dest, cap, *, filtered, debug=False):
    flags = ["-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts"] if debug else ["-v", "error"]
    opts = ["-y", "-threads:v", "1", "-f", "matroska", "-i", source, "-map", "0:v:0", "-an"]
    if filtered:
        opts += ["-vf", "hflip"]
    opts += ["-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3", "-threads:v", "1"]
    if cap is not None:
        opts += ["-frames:v", str(cap)]
    return [app, *flags, *opts, "-f", "matroska", dest]


def run(argv, log, expected=0, *, env=None):
    try:
        result = subprocess.run(argv, capture_output=True, env=environment(env or {}), timeout=20)
    except subprocess.TimeoutExpired as exc:
        log.write_bytes(exc.stderr or b"")
        raise AssertionError(f"{log.stem} did not return") from exc
    log.write_bytes(result.stderr)
    errors = result.stderr.decode(errors="replace")
    assert "Sanitizer:" not in errors and "runtime error:" not in errors, errors[-2000:]
    assert result.returncode == expected, (log.name, result.returncode, errors[-2000:])
    return result


def manual_planes(data, count):
    frame_length = WIDTH * HEIGHT * 3 // 2
    same("source decoded byte count", len(data), count * frame_length)
    output = b"".join(reflected(data[i:i+frame_length], "yuv420p", WIDTH, HEIGHT)
                      for i in range(0, len(data), frame_length))
    luma = WIDTH * HEIGHT
    for start in range(0, len(data), frame_length):
        for lo, hi in ((0, luma), (luma, 5*luma//4), (5*luma//4, frame_length)):
            assert data[start+lo:start+hi] != output[start+lo:start+hi], "fixture plane insensitive to reflection"
    return output


def stock_controls(stock, folder):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    version = good([ffmpeg, "-version"]).stdout.decode().splitlines()[0]
    assert f"version {RELEASE} " in version, version
    filters = good([ffmpeg, "-hide_banner", "-filters"]).stdout.decode().splitlines()
    assert any(len(f.split()) > 2 and f.split()[1] == "hflip" for f in filters), "stock hflip is not registered"
    inputs, cases = {}, {}
    tables = {name: [] for name in COLUMNS}
    folder.mkdir(exist_ok=True, parents=True)
    base = folder / "unfiltered"
    base.mkdir(exist_ok=True)
    for n in sorted({n for n, _ in CASES.values()}):
        src, _, content = make_source(ffmpeg, ffprobe, folder, n, tables)
        stream = content[0]["streams"][0]
        manual = manual_planes(content[3], n)
        raw = folder / f"manual-{n}.yuv"
        raw.write_bytes(manual)
        registered = good([ffmpeg, "-v", "error", "-threads:v", "1", "-f", "matroska", "-i", src, "-map", "0:v:0",
                           "-vf", "hflip", "-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-c:v", "rawvideo",
                           "-threads:v", "1", "-f", "rawvideo", "pipe:1"]).stdout
        same("registered hflip and all manual plane coordinates", registered, manual)
        inputs[n] = src, raw, stream
    for name, (n, cap) in CASES.items():
        src, raw, stream = inputs[n]
        count = n if cap is None else min(n, cap)
        direct = folder / f"{name}-filtered.mkv"
        logs = folder / f"{name}-filtered.log"
        result = run(command(ffmpeg, src, direct, cap, filtered=True, debug=True), logs)
        clocks = stock_trace(result.stderr)
        staged, manual_clocks = stock_command(ffmpeg, folder, name, raw, cap, stream, True)
        content = media(ffmpeg, ffprobe, staged) if count else None
        observed = compare_file(ffmpeg, ffprobe, name, direct, staged, content, count)
        for key in ("enc_in", "encoder_eof", "mux"):
            same(name + " control clock " + key, clocks[key], manual_clocks[key])
        same(name + " encoder output clock", [r[:3] for r in clocks["enc_out"]], [r[:3] for r in manual_clocks["enc_out"]])
        same(name + " output pictures", len(clocks["enc_in"]), count)
        default, _ = stock_command(ffmpeg, base, name, src, cap, stream, False)
        if count:
            default_content = media(ffmpeg, ffprobe, default)
            assert default_content[3] != content[3], f"{name} genuine decoded output does not distinguish filtering"
        cases[name] = dict(source_frames=n, limit=cap, manual_coordinate_bytes=n*WIDTH*HEIGHT*3//2,
                           source_display_pts=[r[0] for r in clocks["dec"][:count]],
                           source_decoder_clocks=[[r[0], r[5]] for r in clocks["dec"][:count]], encoder_clock=clocks["enc_in"],
                           encoder_packet_clock=[r[:3] for r in clocks["enc_out"]], mux=clocks["mux"], **observed)
    return dict(ffmpeg_revision=REVISION, ffmpeg=version, cases=cases)


def filtered_trace(log, expected, successful):
    from recode.parallel_trace import inspect
    t = inspect(log, successful=successful, hflip=True)
    accepted = len(t["accepted"])
    if successful:
        same("original decoder clocks", t["decoder_clocks"], expected["source_decoder_clocks"])
        same("filtered encoder input clock", t["encoder_clocks"], expected["encoder_clock"])
        same("encoder packet clocks", [r[:3] for r in t["receives"]], expected["encoder_packet_clock"])
        same("pre-mux clocks and sizes", [r[:4] for r in t["writes"]], expected["mux"])
        same("encoder output sizes", [r[3] for r in t["receives"]], [r[3] for r in expected["mux"]])
        if accepted and (expected["limit"] is None or expected["limit"] > expected["source_frames"]):
            same("final picture drained from the decoder", t["decoder_drain"], [expected["source_display_pts"][-1]])
        if accepted:
            assert any(r[4] for r in t["receives"]), "no delayed encoder packet during flush"
    return dict(decoded=len(t["decoded"]), offered=len(t["offered"]), transformed=len(t["flipped"]), accepted=accepted,
                encoder_retried=t["attempts"].count(-2), decoder_retried=t["decoder_again"],
                decoder_drain=t["decoder_drain"], encoder_drain=[r[0] for r in t["receives"] if r[4]],
                dropped=len(t["dropped"]), refused=len(t["refused"]), cancelled=t["cancel"],
                header=t["header"], trailer=t["trailers"], workers=t["worker_status"])



def qualify(apps, stock, controls, work):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    source_folder = work / "stock"
    rows = {}
    for name, (n, cap) in CASES.items():
        src = source_folder / f"source-{n}.mkv"
        original = src.read_bytes()
        count = n if cap is None else min(cap, n)
        references = {}
        for mode, ref in (("default", source_folder / "unfiltered" / f"{name}-direct.mkv"),
                          ("hflip", source_folder / f"{name}-filtered.mkv")):
            references[mode] = (ref, media(ffmpeg, ffprobe, ref) if count else None)
        row = {}
        for label, app in apps.items():
            folder = work / label
            folder.mkdir(exist_ok=True)
            results = {}
            for mode in references:
                if label == "baseline" and mode == "hflip":
                    continue
                dest = folder / f"{name}-{mode}.mkv"
                result = run(command(app, src, dest, cap, filtered=mode=="hflip"), dest.with_suffix(".log"), env=TRACE)
                reference, content = references[mode]
                observation = compare_file(ffmpeg, ffprobe, label + " " + mode + " " + name, dest, reference, content, count)
                stderr = result.stderr.decode()
                if label.startswith("diagnostic"):
                    if mode == "hflip":
                        observation["trace"] = filtered_trace(stderr, controls["cases"][name], True)
                    else:
                        from recode.parallel_trace import inspect
                        assert "VIVE_RECODE_FRAME hflip " not in stderr
                        t = inspect(stderr, successful=True)
                        same("unfiltered identity count", len(t["accepted"]), count)
                        observation["original_decoder_planes"] = len(t["accepted"])
                    if cap == 0:
                        assert "VIVE_TRANSCODE read " not in stderr, name
                else:
                    assert "VIVE_" not in stderr, label
                same("input file bytes", src.read_bytes(), original)
                results[mode] = observation
            row[label] = results
        rows[name] = row
    return rows


ALIAS_ERROR = "vive-ffmpeg: write Matroska header: Invalid argument"


def check_alias_refusal(log, *, diagnostic=False):
    errors = [line for line in log.splitlines() if line.startswith("vive-ffmpeg: ")]
    same("alias header diagnostic", errors, [ALIAS_ERROR])
    if diagnostic:
        trace = filtered_trace(log, {}, False)
        lifecycle = {key: trace[key] for key in ("header", "trailer", "cancelled", "workers")}
        same("alias refused before output header", lifecycle,
             {"header": 0, "trailer": 0, "cancelled": 1, "workers": {"decode": 0, "encode": 0}})
        return lifecycle


def check_write_refusal(log):
    writes = []
    packets = []
    for line in log.splitlines():
        row = line.split()
        if row[:2] == ["VIVE_ENCODE_TS", "write"]:
            writes.append(("attempt",))
        elif row[:3] == ["VIVE_ENCODE", "reject", "write"]:
            writes.append(("reject", int(row[4])))
            packets.append(row[3])
        elif row[:2] == ["VIVE_ENCODE", "write"]:
            writes.append((row[2], int(row[4])))
            if row[2] == "error":
                packets.append(row[3])
        elif row[:2] == ["VIVE_ENCODE", "flush"] or row[:3] in (
                ["VIVE_ENCODE", "reject", "flush"], ["VIVE_ENCODE", "reject", "flush_again"]):
            raise AssertionError("unexpected encoder flush in write-refusal trace")
    same("failed third write", writes, [("attempt",), ("ok", 0), ("attempt",), ("ok", 0),
                                        ("attempt",), ("reject", 3), ("error", -22)])
    same("rejected packet reported EINVAL", packets[0], packets[1])
    return writes


def check_failure_trace(case, log):
    t = filtered_trace(log, {}, False)
    if case == "read8":
        assert "VIVE_TRANSCODE reject read " in log
        same("failed read preserves seven complete output pictures", t["accepted"], 7)
    elif case == "write3":
        check_write_refusal(log)
        same("worker cancellation on failed write", t["cancelled"], 1)
        assert t["transformed"], "no transformed picture before write refusal"
    elif case == "cancel-full":
        assert t["cancelled"] == 1 and t["dropped"] == 1 and t["refused"] == 1 and not t["transformed"]
    else:
        raise ValueError(case)
    return t


def failures(apps, stock, work):
    from encode.check import observe
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    source = work / "stock/source-29.mkv"
    original = source.read_bytes()
    full_ref = observe(ffprobe, work / "stock/natural-29-filtered.mkv", nofill=True)
    prefix = work / "stock/hard-read-prefix.mkv"
    run(command(ffmpeg, source, prefix, 7, filtered=True), prefix.with_suffix(".log"))
    prefix_content = media(ffmpeg, ffprobe, prefix)
    result = {}
    for label, app in apps.items():
        if label == "baseline":
            continue
        folder = work / label
        folder.mkdir(exist_ok=True)
        alias_log = run(command(app, source, source, 4, filtered=True), folder / "alias.log", expected=1, env=TRACE)
        check_alias_refusal(alias_log.stderr.decode(), diagnostic=label.startswith("diagnostic"))
        same("source alias leaves input intact", source.read_bytes(), original)
        row = {"alias": {"exit": alias_log.returncode, "input_unchanged": True}}
        if label.startswith("diagnostic"):
            for case, extra in (("read8", {"VIVE_TRANSCODE_FAIL": "read:8"}),
                                ("write3", {"VIVE_ENCODE_FAIL": "write:3"}),
                                ("cancel-full", {"VIVE_PARALLEL_CANCEL_FULL": "1"})):
                dest = folder / f"{case}.mkv"
                p = run(command(app, source, dest, None, filtered=True), dest.with_suffix(".log"), expected=1,
                        env={**TRACE, **extra})
                log = p.stderr.decode()
                t = check_failure_trace(case, log)
                if case == "read8":
                    t["prefix"] = compare_file(ffmpeg, ffprobe, case, dest, prefix, prefix_content, 7)
                elif case == "write3":
                    committed = observe(ffprobe, dest, nofill=True)["packets"]
                    same("first two packets survived a real Matroska write refusal", len(committed), 2)
                    for packet, stock_packet in zip(committed, full_ref["packets"]):
                        for field in ("pts", "dts", "duration", "flags", "data"):
                            same(f"retained prefix packet {field}", packet.get(field), stock_packet.get(field))
                    t["stored_packets"] = len(committed)
                    t["stored_mpeg4_bytes"] = sum(len(packet["data"]) for packet in committed)
                row[case] = dict(exit=p.returncode, **t)
        result[label] = row
    return result


def main():
    work = ARGS.work.resolve()
    stock = ARGS.stock_build.resolve()
    controls = stock_controls(stock, work / "stock")
    report = dict(platform=platform.platform(), source_revision=ARGS.source_revision,
                  compiler_revision=ARGS.compiler_revision, stock=controls)
    apps = {label: app.resolve() for label, app in (("baseline", ARGS.baseline), ("public", ARGS.public),
            ("diagnostic", ARGS.diagnostic), ("public-sanitized", ARGS.public_sanitized),
            ("diagnostic-sanitized", ARGS.diagnostic_sanitized)) if app}
    ARGS.report.parent.mkdir(parents=True, exist_ok=True)
    if apps:
        report["media"] = qualify(apps, stock, controls, work)
        if any(label != "baseline" for label in apps):
            fault_results = failures(apps, stock, work)
            ARGS.report.with_name("faults.json").write_text(json.dumps(fault_results, indent=2) + "\n")
    ARGS.report.write_text(json.dumps(report, separators=(",", ":")) + "\n")
    print(f"Registered hflip and manual plane controls match {len(controls['cases'])} natural/capped cases.")

if __name__ == "__main__":
    main()
