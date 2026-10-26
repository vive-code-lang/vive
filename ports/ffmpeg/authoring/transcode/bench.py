"""Benchmark the public Vive, independent C and stock FFmpeg video commands.

Run once to prepare and compare every output byte. Add --measure for the timed cohort.
"""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from itertools import permutations
import json
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import time

PORT = Path(__file__).resolve().parents[2]
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT))
from fixtures import compare_bytes, verify_reference
from reference import CACHE, REVISION

VIVE = "73f88470bd5d2c50b5ba9bceca22060922732b5d"
C = "c80b91a09650852d92d9aac95bd5a906b9712d7f"
HYBRID = "e0ef85cc40af98180965efd6a411c82dcdf320e7"
ARMS = ("vive", "c", "stock")
CASES = {
    "qtrle-short": ("rgb24", 32, 24, 1, "mov"),
    "qtrle-delta": ("rgb24", 384, 216, 96, "mov"),
    "mpeg4-reordered": ("yuv420p", 320, 192, 72, "mp4"),
}
SEED = 20261026


def checked(argv):
    return subprocess.run(argv, capture_output=True, check=True).stdout


def video_args(exe, arm, movie, pixfmt, dest):
    args = [exe, "-y", "-v", "error", "-threads", "1"]
    if arm == "stock":
        args += ["-nostdin", "-filter_threads", "1"]
    args += ["-i", movie, "-map", "0:v:0", "-pix_fmt", pixfmt]
    if arm == "stock":
        args += ["-fps_mode", "passthrough", "-c:v", "rawvideo", "-threads", "1"]
    return [*args, "-f", "rawvideo", dest]


def emit_rgb(file, width, height, count):
    pixels = bytearray((x * 41 + y * 17 + component * 83) & 255
                       for y in range(height) for x in range(width) for component in range(3))
    for frame in range(count):
        # Three retained images per ten, otherwise a small moving patch. Keyframes
        # come from the encoder GOP, so pictures and packet types are independent.
        if frame and frame % 10 not in (2, 5, 9):
            left, top = 7 * frame % (width - 8), 3 * frame % (height - 3)
            for y in range(top, top + 3):
                for x in range(left, left + 8):
                    off = (y * width + x) * 3
                    pixels[off:off + 3] = bytes((frame * 11 & 255, y * 19 & 255, (frame + x // 4) & 255))
        file.write(pixels)


def emit_yuv(file, width, height, count):
    for frame in range(count):
        for plane, (w, h) in enumerate(((width, height), (width // 2, height // 2), (width // 2, height // 2))):
            # Moving luma/chroma gradients use all three planes, with temporal coherence.
            file.write(bytes((x + 3 * y + 11 * frame + 71 * plane) & 255 for y in range(h) for x in range(w)))


def files(directory, name):
    return directory / (name + "." + CASES[name][-1]), directory / (name + ".raw")


def generate(directory, stock):
    directory.mkdir(parents=True, exist_ok=True)
    for name, (layout, w, h, count, _) in CASES.items():
        movie, raw = files(directory, name)
        with raw.open("wb") as dst:
            (emit_rgb if layout == "rgb24" else emit_yuv)(dst, w, h, count)
        codec = (["-c:v", "qtrle", "-g", "12"] if layout == "rgb24" else
                 ["-c:v", "mpeg4", "-q:v", "4", "-bf", "2", "-g", "24"])
        checked([stock, "-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1",
                 "-f", "rawvideo", "-pix_fmt", layout, "-s", f"{w}x{h}", "-r", "24", "-i", raw,
                 *codec, "-pix_fmt", layout, "-threads", "1", "-movflags", "+faststart", movie])


def characterize(probe, movie, name):
    layout, w, h, n, _ = CASES[name]
    document = json.loads(checked([probe, "-v", "error", "-threads", "1", "-select_streams", "v:0",
                                   "-show_entries", "stream=codec_name,width,height,pix_fmt,has_b_frames:"
                                   "packet=pts,dts,pos,size,flags:frame=pict_type,best_effort_timestamp",
                                   "-of", "json", movie]))
    stream, = document["streams"]
    expected_codec = "qtrle" if layout == "rgb24" else "mpeg4"
    assert (stream["codec_name"], stream["width"], stream["height"], stream["pix_fmt"]) == (expected_codec, w, h, layout)
    sequence = document["packets_and_frames"]
    packets = [x for x in sequence if x["type"] == "packet"]
    display = [x for x in sequence if x["type"] == "frame"]
    assert len(display) == len(packets) == n
    assert [x["best_effort_timestamp"] for x in display] == sorted(x["pts"] for x in packets)
    evidence = {"frames": n, "stream": stream, "encoded_bytes": movie.stat().st_size}
    if layout == "rgb24":
        data, kinds = movie.read_bytes(), Counter()
        for pkt in packets:
            start, size = int(pkt["pos"]), int(pkt["size"])
            if size < 8:
                kind = "retained"
            elif int.from_bytes(data[start + 4:start + 6], "big") & 8:
                kind = "partial-line delta"
            else:
                kind = "key" if "K" in pkt["flags"] else "full-line delta"
            kinds[kind] += 1
        assert kinds["key"] and (n == 1 or min(kinds["partial-line delta"], kinds["retained"]) > 0), kinds
        evidence["packet_kinds"] = dict(kinds)
    else:
        types = Counter(f["pict_type"] for f in display)
        reordered = sum(p["pts"] != p["dts"] for p in packets)
        last = max(i for i, event in enumerate(sequence) if event["type"] == "packet")
        tail = [e["best_effort_timestamp"] for e in sequence[last + 1:]]
        assert stream["has_b_frames"] and types["B"] and reordered and tail
        evidence.update(picture_types=dict(types), pts_different_from_dts=reordered,
                        frames_after_last_packet=len(tail))
    return evidence


def validate(bins, directory):
    evidence = {}
    for name, (layout, w, h, n, _) in CASES.items():
        movie, input_raw = files(directory, name)
        facts = characterize(bins["stock"].with_name("ffprobe"), movie, name)
        scratch = directory / "decode.raw"
        checked(video_args(bins["stock"], "stock", movie, layout, scratch))
        oracle = scratch.read_bytes()
        expected_bytes = n * (w * h * 3 if layout == "rgb24" else w * h * 3 // 2)
        assert len(oracle) == expected_bytes, (name, len(oracle), expected_bytes)
        if layout == "rgb24":
            compare_bytes(name + "/stock-known-pixels", oracle, input_raw.read_bytes())
        for arm in ("c", "vive"):
            checked(video_args(bins[arm], arm, movie, layout, scratch))
            compare_bytes(name + "/" + arm, scratch.read_bytes(), oracle)
        evidence[name] = {**facts, "raw_bytes_all_arms": len(oracle),
                          "known_lossless_pixels_compared": layout == "rgb24"}
        scratch.unlink()
    return evidence


def describe(bins, hybrid):
    banner = verify_reference(bins["stock"])
    hybrid_banner = checked([hybrid / "ffprobe", "-version"]).decode().splitlines()
    assert hybrid_banner[0].startswith("ffprobe version 8.1.1 ") and "--enable-libvive-qtrle" in hybrid_banner[2]
    assert [line for line in banner if line.startswith("libav")] == [line for line in hybrid_banner if line.startswith("libav")]
    def label(value):
        return str(value).replace(str(ROOT) + "/", "")
    binaries = {}
    for arm, exe in bins.items():
        symbols = set(checked(["nm", "-gj", exe]).decode().splitlines())
        wanted = {"_avcodec_send_packet", "_ff_mpeg4_decoder", "_vive_transcode", "_vive_qtrle_rgb24_pass"}
        present = sorted(wanted & symbols)
        assert "_avcodec_send_packet" in symbols
        assert ("_vive_transcode" in symbols and "_vive_qtrle_rgb24_pass" in symbols) == (arm != "stock")
        image = checked(["otool", "-L", exe]).decode().splitlines()[1:]
        binaries[arm] = {"path": label(exe), "bytes": exe.stat().st_size,
                         "symbols": present, "dynamic_libraries": [s.strip().split(" (")[0] for s in image]}
    assert binaries["vive"]["dynamic_libraries"] == binaries["c"]["dynamic_libraries"]
    return {"host": {"platform": platform.platform(), "cpu": checked(["sysctl", "-n", "machdep.cpu.brand_string"]).decode().strip(),
                     "machine": platform.machine(), "python": platform.python_version()},
            "sources": {"vive_driver_and_host": VIVE, "independent_c_submission": C,
                        "hybrid_library_release": HYBRID, "ffmpeg": REVISION},
            "stock_banner": banner, "hybrid_library_build": label(hybrid),
            "hybrid_banner": [s.replace(str(ROOT), "$VIVE_ROOT") for s in hybrid_banner],
            "binaries": binaries,
            "commands": {arm: [str(s) for s in video_args(arm, arm, "INPUT", "PIXFMT", "/dev/null")]
                         for arm in bins}}


def five(values):
    q1, median, q3 = statistics.quantiles(values, n=4, method="inclusive")
    return {"median": median, "q25": q1, "q75": q3}


def measure(bins, directory):
    rng = random.Random(SEED)
    schedules = {}
    for name in CASES:
        orders = list(permutations(ARMS)) * 2
        rng.shuffle(orders)
        schedules[name] = orders
    for name, (layout, *_) in CASES.items():
        movie, _ = files(directory, name)
        for arm in ARMS:
            checked(video_args(bins[arm], arm, movie, layout, "/dev/null"))

    rows = []
    for block in range(12):
        workloads = list(CASES)
        rng.shuffle(workloads)
        for name in workloads:
            movie, _ = files(directory, name)
            for pos, arm in enumerate(schedules[name][block], 1):
                argv = video_args(bins[arm], arm, movie, CASES[name][0], "/dev/null")
                start = time.perf_counter_ns()
                proc = subprocess.run(argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                elapsed = time.perf_counter_ns() - start
                if proc.returncode:
                    raise RuntimeError(f"{argv}: {proc.stderr.decode(errors='replace')}")
                rows.append({"block": block + 1, "workload": name, "position": pos, "arm": arm, "wall_ns": elapsed})
    summary = {}
    for name in CASES:
        blocks = [{r["arm"]: r["wall_ns"] for r in rows if r["workload"] == name and r["block"] == b}
                  for b in range(1, 13)]
        summary[name] = {"elapsed_ms": {a: five([b[a] / 1e6 for b in blocks]) for a in ARMS},
                         "paired_ratios": {f"{a}/{b}": five([block[a] / block[b] for block in blocks])
                                           for a, b in (("vive", "c"), ("vive", "stock"), ("c", "stock"))}}
    return rows, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=CACHE / "vive-media-twelve-builtin/stock/ffmpeg")
    parser.add_argument("--vive", type=Path, default=CACHE / f"releases/{VIVE}/hybrid/vive-ffmpeg")
    parser.add_argument("--c", type=Path, default=CACHE / "transcode-authoring/c/grade/hybrid/vive-ffmpeg")
    parser.add_argument("--hybrid", type=Path, default=CACHE / "vive-media-twelve-builtin/vive",
                        help="the actual hybrid FFmpeg library build linked to both public applications")
    parser.add_argument("--fixtures", type=Path, default=CACHE / "transcode-bench-fixtures")
    parser.add_argument("--measure", action="store_true", help="reuse prepared fixtures, recheck outputs and time 12 blocks")
    parser.add_argument("--output", type=Path, help="measured JSON output; TSV is written beside it")
    args = parser.parse_args()
    bins = {a: getattr(args, a).resolve() for a in ARMS}
    result = describe(bins, args.hybrid.resolve())
    if not args.measure:
        generate(args.fixtures, bins["stock"])
    result["validation"] = validate(bins, args.fixtures)
    if not args.measure:
        print(json.dumps(result["validation"], indent=2))
        return
    if args.output is None:
        parser.error("--measure needs --output")
    result["started_utc"] = datetime.now(timezone.utc).isoformat()
    rows, result["summary"] = measure(bins, args.fixtures)
    result["ended_utc"] = datetime.now(timezone.utc).isoformat()
    result["design"] = {"blocks_per_workload": 12, "observations": len(rows), "seed": SEED,
                        "warmup": "one complete untimed invocation per workload and arm following byte validation",
                        "order": "each of six arm orders twice per workload; shuffled workloads each block",
                        "sink": "/dev/null", "clock": "time.perf_counter_ns from before spawn through child exit",
                        "quantiles": "inclusive quartiles; elapsed in ms; paired ratios from within block"}
    raw = args.output.with_suffix(".tsv")
    result["raw_rows"] = raw.name
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with raw.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
