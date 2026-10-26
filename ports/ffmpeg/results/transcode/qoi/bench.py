"""Qualify concatenated QOI images, then compare four complete video-to-image commands."""
import argparse
from collections import Counter
from datetime import datetime, timezone
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import sys
import tempfile
import time

PORT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(PORT / "authoring/transcode"))
import hflip_bench as hf
sys.path.insert(0, str(PORT / "transcode"))
import qoi_check as qoi

CASES = ("qtrle-short", "qtrle-delta", "qtrle-odd")
ARMS = ("vive-plain", "stock-plain", "vive-hflip", "stock-hflip")
SEED = 20261028
APP_RELEASE = "e8fa3ab15fe8870058a99dba674c7db2ae39c569"
LIBRARY_RELEASE = "fc65c01c0218edebe81aa1181edcd720a85448f2"
MEDIA = hf.base.CACHE / "vive-media-reverse-builtin"


def command(exe, arm, movie, dest):
    stock, flip = arm.startswith("stock"), arm.endswith("hflip")
    args = qoi.argv(exe, movie, dest=dest, stock=stock, flip=flip, overwrite=True)
    if not stock:
        args[1:1] = ["-v", "error", "-threads", "1"]
    return args


def capture(exe, arm, movie, dest):
    hf.base.checked(command(exe, arm, movie, dest))
    return dest.read_bytes()


def packets(data, want, w, h, n, label):
    stride = 3 * w * h
    frames = qoi.decode_packets(data, w, h)
    assert len(frames) == n
    opcodes = Counter()
    for i, frame in enumerate(frames):
        hf.base.compare_bytes(f"{label}/frame-{i}", frame.rgb, want[i*stride:(i+1)*stride])
        opcodes.update(frame.opcodes)
    return {"frames": len(frames), "bytes": len(data), "packet_sizes": [len(f.data) for f in frames],
            "colorspace_flags": sorted({f.space for f in frames}), "opcodes": dict(opcodes)}


def stock_decode(stock, stream, want):
    rgb = hf.base.checked([stock, "-nostdin", "-v", "error", "-xerror", "-threads", "1",
                           "-f", "image2pipe", "-c:v", "qoi", "-i", stream, "-map", "0:v:0",
                           "-pix_fmt", "rgb24", "-fps_mode", "passthrough", "-threads", "1", "-f", "rawvideo", "pipe:1"])
    hf.base.compare_bytes(stream.name + "/stock-native-qoi-decode", rgb, want)


def qualify(bins, fixtures, cache, revision):
    cache.mkdir(parents=True, exist_ok=True)
    output = cache / "stock-decoded.rgb"
    verified = {}
    for name in CASES:
        _, w, h, n, ext = hf.CASES[name]
        movie = fixtures / f"{name}.{ext}"
        facts = hf.characterize(bins["stock"].with_name("ffprobe"), movie, name)
        hf.base.checked(hf.base.video_args(bins["stock"], "stock", movie, "rgb24", output))
        raw = output.read_bytes()
        hf.base.compare_bytes(name + "/known-decoded-rgb", raw, (fixtures / (name + ".raw")).read_bytes())
        assert len(raw) == n * w * h * 3
        results = {}
        for mode in ("plain", "hflip"):
            want = hf.reflect(raw, "rgb24", w, h) if mode == "hflip" else raw
            stock_data = capture(bins["stock"], "stock-" + mode, movie, cache / f"{name}-stock-{mode}.stream")
            baseline = packets(stock_data, want, w, h, n, name + "/stock-" + mode)
            results[mode] = {"stock": baseline}
            if "vive" in bins:
                actual = capture(bins["vive"], "vive-" + mode, movie, cache / f"{name}-vive-{mode}.stream")
                # Identical streams have the same packet boundaries, opcodes and RGB.
                same = actual == stock_data
                candidate = baseline if same else packets(actual, want, w, h, n, name + "/vive-" + mode)
                results[mode].update(vive=candidate, encoded_bytes_equal=same)
            for arm in bins:
                stock_decode(bins["stock"], cache / f"{name}-{arm}-{mode}.stream", want)
            results[mode]["stock_native_decode_compared"] = list(bins)
        verified[name] = {"input": facts, "decoded_rgb_bytes": len(raw), "outputs": results}
    output.unlink()
    report = {"checked_revision": revision, "qualified_arms": sorted(bins), "workloads": verified}
    (cache / "qualification.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def schedule(bins, fixtures):
    jobs = {(name, arm): command(bins[arm.split("-")[0]], arm, fixtures / (name + ".mov"), "/dev/null")
            for name in CASES for arm in ARMS}
    for cmd in jobs.values():
        hf.base.checked(cmd)
    rng = random.Random(SEED)
    orders = {name: list(permutations(ARMS)) for name in CASES}
    for order in orders.values():
        rng.shuffle(order)
    rows = []
    for block in range(24):
        names = list(CASES)
        rng.shuffle(names)
        for name in names:
            for pos, arm in enumerate(orders[name][block], 1):
                start = time.perf_counter_ns()
                p = subprocess.run(jobs[name, arm], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                elapsed = time.perf_counter_ns() - start
                if p.returncode:
                    raise RuntimeError(f"{name}/{arm}: {p.stderr.decode(errors='replace')}")
                rows.append({"block": block + 1, "workload": name, "position": pos, "arm": arm, "wall_ns": elapsed})
    return rows


def summarize(rows):
    ratios = (("vive-plain", "stock-plain"), ("vive-hflip", "stock-hflip"),
              ("vive-hflip", "vive-plain"), ("stock-hflip", "stock-plain"))
    summary = {}
    for name in CASES:
        blocks = [{r["arm"]: r["wall_ns"] for r in rows if r["workload"] == name and r["block"] == n}
                  for n in range(1, 25)]
        summary[name] = {"wall_ms": {arm: hf.base.five([b[arm] / 1e6 for b in blocks]) for arm in ARMS},
                         "paired_ratios": {a + "/" + c: hf.base.five([b[a] / b[c] for b in blocks]) for a, c in ratios}}
    return summary


def metadata(bins, revision, library, library_revision):
    root = hf.base.ROOT
    paths = {k: {"path": str(p).replace(str(root) + "/", ""), "bytes": p.stat().st_size} for k, p in bins.items()}
    flags = hf.base.checked([library / "ffprobe", "-version"]).decode().splitlines()
    assert "--enable-libvive-qoi" in flags[2] and "--enable-libvive-qtrle" in flags[2]
    for arm, path in bins.items():
        symbols = set(hf.base.checked(["nm", "-gj", path]).decode().splitlines())
        wanted = {"_avcodec_send_packet", "_vive_transcode", "_vive_hflip_row", "_vive_qoi_encode", "_vive_qtrle_rgb24_pass"}
        paths[arm]["symbols"] = sorted(symbols & wanted)
        assert paths[arm]["symbols"] == sorted(wanted if arm == "vive" else {"_avcodec_send_packet"})
        paths[arm]["dynamic_libraries"] = [s.strip().split(" (")[0] for s in hf.base.checked(["otool", "-L", path]).decode().splitlines()[1:]]
    return {"host": {"platform": platform.platform(), "cpu": hf.base.checked(["sysctl", "-n", "machdep.cpu.brand_string"]).decode().strip(),
                     "python": platform.python_version()},
            "checked_app_revision": revision, "ffmpeg_library_release": library_revision, "upstream_revision": hf.base.REVISION,
            "stock_version": hf.base.verify_reference(bins["stock"]), "hybrid_version": [s.replace(str(root), "$VIVE_ROOT") for s in flags],
            "binaries": paths, "commands": {a: [str(x) for x in command(a, a, "INPUT", "/dev/null")] for a in ARMS}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, default=MEDIA / "stock/ffmpeg")
    p.add_argument("--vive", type=Path, help="qualified public binary; omit for a stock fixture check")
    p.add_argument("--revision", default=APP_RELEASE, help="exact checked application release")
    p.add_argument("--library", type=Path, default=MEDIA / "vive")
    p.add_argument("--library-revision", default=LIBRARY_RELEASE)
    p.add_argument("--fixtures", type=Path, default=hf.FIXTURES)
    p.add_argument("--cache", type=Path, default=hf.base.CACHE / "transcode-qoi-bench")
    p.add_argument("--prepare-fixtures", action="store_true")
    p.add_argument("--measure", type=Path, metavar="RESULT_JSON", help="measure previously qualified files and write raw TSV")
    args = p.parse_args()
    bins = {"stock": args.stock.resolve()}
    if args.vive:
        bins["vive"] = args.vive.resolve()
    if args.prepare_fixtures:
        hf.generate(args.fixtures, bins["stock"])
    if not args.measure:
        receipt = qualify(bins, args.fixtures, args.cache, args.revision)
        for name, case in receipt["workloads"].items():
            print(name, case["input"]["frames"], "frames", {m: v["stock"]["bytes"] for m, v in case["outputs"].items()})
        return
    if not args.vive or not args.revision:
        p.error("--measure requires --vive and --revision")
    receipt = json.loads((args.cache / "qualification.json").read_text())
    assert receipt["checked_revision"] == args.revision and receipt["qualified_arms"] == ["stock", "vive"]
    # Replay all four arms and compare their entire streams with the independently
    # decoded qualification outputs. Keep this check and metadata outside the timer.
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp) / "replay.qoi"
        for name in CASES:
            for arm in ARMS:
                data = capture(bins[arm.split("-")[0]], arm, args.fixtures / (name + ".mov"), dest)
                hf.base.compare_bytes(name + "/" + arm, data, (args.cache / f"{name}-{arm}.stream").read_bytes())
    report = {**metadata(bins, args.revision, args.library.resolve(), args.library_revision), "validation": receipt}
    report["loadavg_start"] = os.getloadavg()
    report["started_utc"] = datetime.now(timezone.utc).isoformat()
    rows = schedule(bins, args.fixtures)
    report["ended_utc"] = datetime.now(timezone.utc).isoformat()
    report["loadavg_end"] = os.getloadavg()
    report["design"] = {"rounds_per_input": 24, "observations": len(rows), "seed": SEED, "sink": "/dev/null",
                        "clock": "perf_counter_ns from before process creation through exit",
                        "order": "all 24 permutations once per input, workloads shuffled within each block",
                        "warmup": "one untimed complete invocation per arm and input", "quantiles": "inclusive"}
    report["summary"] = summarize(rows)
    raw = args.measure.with_suffix(".tsv")
    report["raw"] = raw.name
    args.measure.parent.mkdir(parents=True, exist_ok=True)
    hf.save_rows(raw, rows)
    args.measure.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
