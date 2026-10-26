"""Compare the two-worker hflip with stock and an independently reversed raw input."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from recode.check import CASES, compare_file
from recode.parallel_check import ACQUIRED, TRACE, build_native_probe, command, environment, save_log
from recode.parallel_trace import inspect
from recode.stock_check import WIDTH, HEIGHT, command as raw_command, media, same, trace


def reverse_rows(pixels, count):
    out, start = bytearray(), 0
    for _ in range(count):
        for size, rows in ((WIDTH, HEIGHT), (WIDTH//2, HEIGHT//2), (WIDTH//2, HEIGHT//2)):
            for _ in range(rows):
                out += pixels[start:start+size][::-1]
                start += size
    assert start == len(pixels)
    return out


def filtered_command(app, src, dst, cap):
    args = command(app, src, dst, cap)
    i = args.index("-c:v")
    return args[:i] + ["-vf", "hflip"] + args[i:]


def check_write_refusal(log):
    t = inspect(log, successful=False, hflip=True)
    same("worker cancellation on failed write", t["cancel"], 1)
    rows = [line.split() for line in log.splitlines() if line.startswith("VIVE_ENCODE ")]
    writes = [r for r in rows if r[1] == "write" or r[1:3] == ["reject", "write"]]
    same("failed third write", [r[1:3] for r in writes],
         [["write", "ok"], ["write", "ok"], ["reject", "write"], ["write", "error"]])
    same("injected write ordinal", writes[2][-1], "3")
    assert not any(r[1] == "flush" for r in rows)
    assert t["flipped"]


def run(stock, corpus, libraries, apps, work, cc):
    ffmpeg, ffprobe = stock / "ffmpeg", stock / "ffprobe"
    work.mkdir(parents=True, exist_ok=True)
    sources = {}
    for n in sorted({n for n, _ in CASES.values()}):
        src = corpus / f"source-{n}.mkv"
        parsed, _, _, pixels = media(ffmpeg, ffprobe, src)
        raw_file = work / f"manual-{n}.yuv"
        raw_file.write_bytes(reverse_rows(pixels, n))
        assert raw_file.read_bytes() != pixels
        sources[n] = src, parsed["streams"][0], raw_file
        if n == 29:
            (work / "original-29.yuv").write_bytes(pixels)

    report = {"cases": {}, "retained_frames": {}}
    for name, (n, cap) in CASES.items():
        src, stream, raw_file = sources[n]
        count = n if cap is None else min(n, cap)
        stock_out = work / f"{name}-stock.mkv"
        argv = filtered_command(ffmpeg, src, stock_out, cap)
        argv[1:3] = ["-nostats", "-hide_banner", "-loglevel", "verbose", "-debug_ts"]
        result = subprocess.run(argv, capture_output=True, check=True)
        (work / f"{name}-stock.log").write_bytes(result.stderr)
        expected = trace(result.stderr)
        raw_out, raw_trace = raw_command(ffmpeg, work, name, raw_file, cap, stream, True)
        for key in ("enc_in", "enc_out", "mux", "encoder_eof"):
            same(key, expected[key], raw_trace[key])
        content = media(ffmpeg, ffprobe, raw_out) if count else None
        compare_file(ffmpeg, ffprobe, name, stock_out, raw_out, content, count)
        arms = report["cases"][name] = {}
        for label, app in apps.items():
            dst = work / f"{name}-{label}.mkv"
            hooks = label.startswith("diagnostic")
            result = subprocess.run(filtered_command(app, src, dst, cap), capture_output=True,
                                    env=environment(TRACE if hooks else {}), timeout=20)
            log = save_log(work, f"{name}-{label}", result.stderr, result.returncode, 0)
            row = arms[label] = compare_file(ffmpeg, ffprobe, name, dst, stock_out, content, count)
            if hooks:
                t = inspect(log, successful=True, hflip=True)
                same("native acquisitions", t["acquired"], ACQUIRED)
                same("filtered display clock", t["encoder_clocks"], expected["enc_in"])
                same("encoder packet clocks", [r[:3] for r in t["receives"]], [r[:3] for r in expected["enc_out"]])
                same("pre-mux clocks and sizes", [r[:4] for r in t["writes"]], expected["mux"])
                row.update(detached_frames=len(t["flipped"]), send_retries=t["attempts"].count(-2))
    for label, app in apps.items():
        if label.startswith("diagnostic"):
            refusal = work / f"{label}-refused.mkv"
            result = subprocess.run(filtered_command(app, sources[29][0], refusal, None), capture_output=True,
                                    env=environment({**TRACE, "VIVE_ENCODE_FAIL": "write:3"}), timeout=20)
            log = save_log(work, f"{label}-refused", result.stderr, result.returncode, 1)
            check_write_refusal(log)
            exe = work / f"{label}-frames"
            build_native_probe(libraries, PORT, app, "sanitized" in label, PORT / "recode/hflip_frame_check.c", exe, cc)
            result = subprocess.run([exe, sources[29][0], work / "original-29.yuv"], capture_output=True, check=True)
            report["retained_frames"][label] = json.loads(result.stdout)
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(apps)} applications matched {len(CASES)} stock cases and the independently reversed raw video")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock-build", "corpus", "ffmpeg-build", "public", "diagnostic", "work"):
        p.add_argument("--"+key, type=Path, required=True)
    for key in ("public-sanitized", "diagnostic-sanitized"):
        p.add_argument("--"+key, type=Path)
    p.add_argument("--cc")
    a = p.parse_args()
    apps = {}
    for label in ("public", "diagnostic", "public-sanitized", "diagnostic-sanitized"):
        path = getattr(a, label.replace("-", "_"))
        if path:
            apps[label] = path.resolve()
    run(a.stock_build.resolve(), a.corpus.resolve(), a.ffmpeg_build.resolve(), apps, a.work.resolve(), a.cc)
