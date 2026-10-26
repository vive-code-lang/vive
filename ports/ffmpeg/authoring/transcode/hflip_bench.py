"""Compare public video hflip commands and their separately timed production row objects."""
import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
from itertools import permutations
import json
from pathlib import Path
import random
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench as base

SOURCE = "abffd1d6fa7d217657169c0d8a30acccc1e43e0b"
LIBRARY = "3859745a7f5d4e7df23629f502516a61c447a75a"
MEDIA = base.CACHE / "vive-media-windows-builtin"
PUBLIC = base.CACHE / f"releases/{SOURCE}/public"
FIXTURES = base.CACHE / "hflip-bench-fixtures"
CASES = {**base.CASES, "qtrle-odd": ("rgb24", 383, 215, 96, "mov"),
         "mpeg4-odd": ("yuv420p", 319, 191, 72, "mp4")}
PROCESS_ARMS = ("vive", "c", "stock", "plain")
ROW_SHAPES = ((32, 3), (383, 3), (384, 3), (160, 1), (319, 1), (320, 1))
SEED = 20261027


def planes(layout, w, h):
    return [(w, h, 3)] if layout == "rgb24" else [(w, h, 1)] + [((w + 1) // 2, (h + 1) // 2, 1)] * 2


def reflect(raw, layout, w, h):
    """Reverse x within each channel and plane. Frame order and row order are unchanged."""
    shape = planes(layout, w, h)
    frame_bytes = sum(pw * ph * unit for pw, ph, unit in shape)
    assert len(raw) % frame_bytes == 0
    result = bytearray(len(raw))
    for start in range(0, len(raw), frame_bytes):
        pos = start
        for pw, ph, unit in shape:
            stride = pw * unit
            for _ in range(ph):
                end = pos + stride
                for channel in range(unit):
                    result[pos + channel:end:unit] = raw[pos + channel:end:unit][::-1]
                pos = end
    return bytes(result)


def generate(directory, stock):
    base.generate(directory, stock)
    for name in ("qtrle-odd", "mpeg4-odd"):
        layout, w, h, n, ext = CASES[name]
        raw, movie = directory / (name + ".raw"), directory / f"{name}.{ext}"
        with raw.open("wb") as file:
            if layout == "rgb24":
                base.emit_rgb(file, w, h, n)
            else:
                for frame in range(n):
                    for plane, (pw, ph, _) in enumerate(planes(layout, w, h)):
                        file.write(bytes((x + 3*y + 11*frame + 71*plane) & 255 for y in range(ph) for x in range(pw)))
        codec = (["-c:v", "qtrle", "-g", "12"] if layout == "rgb24" else
                 ["-c:v", "mpeg4", "-q:v", "4", "-bf", "2", "-g", "24"])
        base.checked([stock, "-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1",
                      "-f", "rawvideo", "-pix_fmt", layout, "-s", f"{w}x{h}", "-r", "24", "-i", raw,
                      *codec, "-pix_fmt", layout, "-threads", "1", "-movflags", "+faststart", movie])


def characterize(probe, movie, name):
    if name in base.CASES:
        return base.characterize(probe, movie, name)
    layout, w, h, n, _ = CASES[name]
    doc = json.loads(base.checked([probe, "-v", "error", "-threads", "1", "-select_streams", "v:0",
                                    "-show_entries", "stream=codec_name,width,height,pix_fmt,has_b_frames:"
                                    "packet=pts,dts,pos,size,flags:frame=pict_type,best_effort_timestamp",
                                    "-of", "json", movie]))
    stream, = doc["streams"]
    assert (stream["width"], stream["height"], stream["pix_fmt"]) == (w, h, layout)
    events = doc["packets_and_frames"]
    packets = [e for e in events if e["type"] == "packet"]
    frames = [e for e in events if e["type"] == "frame"]
    assert len(packets) == len(frames) == n
    assert [e["best_effort_timestamp"] for e in frames] == sorted(e["pts"] for e in packets)
    info = {"frames": n, "stream": stream, "encoded_bytes": movie.stat().st_size}
    if layout == "rgb24":
        encoded, kinds = movie.read_bytes(), Counter()
        for p in packets:
            pos, size = int(p["pos"]), int(p["size"])
            kind = ("retained" if size < 8 else "partial-line delta" if
                    int.from_bytes(encoded[pos + 4:pos + 6], "big") & 8 else "key" if "K" in p["flags"] else "full-line delta")
            kinds[kind] += 1
        assert stream["codec_name"] == "qtrle" and all(kinds[k] for k in ("key", "partial-line delta", "retained"))
        info["packet_kinds"] = dict(kinds)
    else:
        types = Counter(e["pict_type"] for e in frames)
        reordered = sum(p["pts"] != p["dts"] for p in packets)
        last = max(i for i, e in enumerate(events) if e["type"] == "packet")
        tail = len(events) - last - 1
        assert stream["codec_name"] == "mpeg4" and stream["has_b_frames"] and types["B"] and reordered and tail
        info.update(picture_types=dict(types), pts_different_from_dts=reordered, frames_after_last_packet=tail)
    return info


def command(exe, arm, movie, layout, out, filtered=True):
    args = base.video_args(exe, arm, movie, layout, out)
    if filtered:
        i = args.index("-pix_fmt")
        args[i:i] = ["-vf", "hflip"]
    return args


def verify(bins, directory):
    facts = {}
    for name, (layout, w, h, n, ext) in CASES.items():
        movie, out = directory / f"{name}.{ext}", directory / "decode.raw"
        info = characterize(bins["stock"].with_name("ffprobe"), movie, name)
        base.checked(command(bins["stock"], "stock", movie, layout, out, False))
        raw = out.read_bytes()
        assert len(raw) == n * sum(pw*ph*unit for pw, ph, unit in planes(layout, w, h))
        if layout == "rgb24":
            base.compare_bytes(name + "/known-qtrle-pixels", raw, (directory / (name + ".raw")).read_bytes())
        expected = reflect(raw, layout, w, h)
        assert expected != raw
        for arm, exe in bins.items():
            if arm != "stock":
                base.checked(command(exe, arm, movie, layout, out, False))
                base.compare_bytes(name + "/" + arm + "/plain", out.read_bytes(), raw)
            base.checked(command(exe, arm, movie, layout, out))
            base.compare_bytes(name + "/" + arm + "/hflip", out.read_bytes(), expected)
        out.unlink()
        facts[name] = {**info, "decoded_bytes": len(raw), "planes": planes(layout, w, h),
                       "compared_plain_and_flipped": list(bins), "qtrle_original_compared": layout == "rgb24"}
    return facts


def process_measure(bins, directory):
    sources = {**bins, "plain": bins["vive"]}
    argv = {(name, arm): command(exe, arm, directory / f"{name}.{ext}", layout, "/dev/null", arm != "plain")
            for name, (layout, _, _, _, ext) in CASES.items() for arm, exe in sources.items()}
    for cmd in argv.values():
        base.checked(cmd)
    rng = random.Random(SEED)
    orders = {name: list(permutations(PROCESS_ARMS)) for name in CASES}
    for schedule in orders.values():
        rng.shuffle(schedule)
    rows = []
    for block in range(24):
        cases = list(CASES)
        rng.shuffle(cases)
        for name in cases:
            for pos, arm in enumerate(orders[name][block], 1):
                start = time.perf_counter_ns()
                proc = subprocess.run(argv[name, arm], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.PIPE)
                elapsed = time.perf_counter_ns() - start
                if proc.returncode:
                    raise RuntimeError(f"{name}/{arm}: {proc.stderr.decode(errors='replace')}")
                rows.append({"block": block + 1, "workload": name, "position": pos, "arm": arm, "wall_ns": elapsed})
    return rows


def summarize(rows, arms, unit):
    result = {}
    for case in dict.fromkeys(row["workload"] for row in rows):
        matching = [row for row in rows if row["workload"] == case]
        blocks = sorted({row["block"] for row in matching})
        paired = [{row["arm"]: row[unit] for row in matching if row["block"] == block} for block in blocks]
        ratios = (("vive", "c"), ("vive", "stock"), ("c", "stock"), ("vive", "plain")) if "stock" in arms else (("vive", "c"),)
        result[case] = {"per_arm": {a: base.five([x[a] for x in paired]) for a in arms},
                        "paired_ratios": {f"{a}/{b}": base.five([x[a] / x[b] for x in paired]) for a, b in ratios}}
    return result


def row_binaries(objects, directory):
    harness = base.PORT / "results/transcode/hflip/bench_row.c"
    bins = {}
    for arm, obj in objects.items():
        binary = directory / ("rows-" + arm)
        base.checked(["cc", "-O3", "-std=c11", "-fno-lto", harness, obj, "-o", binary])
        base.checked([binary, "--verify"])
        bins[arm] = binary
    return bins


def rows_measure(bins):
    rng, rows = random.Random(SEED + 1), []
    orders = {shape: [("vive", "c"), ("c", "vive")] * 6 for shape in ROW_SHAPES}
    for order in orders.values():
        rng.shuffle(order)
    for block in range(12):
        shapes = list(ROW_SHAPES)
        rng.shuffle(shapes)
        for pixels, unit in shapes:
            iterations = (8 * 1024 * 1024) // (pixels * unit)
            samples = []
            for pos, arm in enumerate(orders[pixels, unit][block], 1):
                result = json.loads(base.checked([bins[arm], "--time", str(pixels), str(unit), str(iterations)]))
                elapsed = result["elapsed_ns"]
                assert (result["pixels"], result["unit"], result["iterations"]) == (pixels, unit, iterations) and elapsed > 0
                samples.append(result["sample"])
                rows.append({"block": block + 1, "workload": f"{pixels}x{unit}", "position": pos, "arm": arm,
                             "elapsed_ns": elapsed, "iterations": iterations, "ns_per_row": elapsed / iterations,
                             "sample": result["sample"]})
            assert samples[0] == samples[1]
    return rows


def source_info(control_source, control_rev):
    import tiktoken
    sources = {"vive": (SOURCE, base.PORT / "hflip.vive"), "c": (control_rev, control_source)}
    result = {}
    for arm, (revision, path) in sources.items():
        relpath = path.resolve().relative_to(base.ROOT)
        actual = path.read_bytes()
        base.compare_bytes(str(relpath), actual, base.checked(["git", "-C", base.ROOT, "show", f"{revision}:{relpath}"]))
        result[arm] = {"path": str(relpath), "source_revision": revision, "bytes": len(actual),
                       "lines": len(actual.splitlines()),
                       "tokens": {encoding: len(tiktoken.get_encoding(encoding).encode(actual.decode()))
                                  for encoding in ("o200k_base", "cl100k_base")}}
    return {"tokenizer_version": tiktoken.__version__, "full_source_including_comments": result}


def save_rows(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, default=MEDIA / "stock/ffmpeg")
    parser.add_argument("--vive", type=Path, default=PUBLIC / "vive-ffmpeg")
    parser.add_argument("--c", type=Path, help="qualified C row linked to the otherwise identical checked app")
    parser.add_argument("--c-row", type=Path, help="exact native C row object linked to that executable")
    parser.add_argument("--c-source", type=Path)
    parser.add_argument("--c-revision")
    parser.add_argument("--fixtures", type=Path, default=FIXTURES)
    parser.add_argument("--prepare", action="store_true", help="generate the deterministic fixtures")
    parser.add_argument("--measure", type=Path, metavar="RESULT_JSON", help="time qualified arms and save raw TSV beside RESULT_JSON")
    args = parser.parse_args()
    bins = {"stock": args.stock.resolve(), "vive": args.vive.resolve()}
    if args.c:
        bins["c"] = args.c.resolve()
    base.verify_reference(bins["stock"])
    if args.prepare:
        generate(args.fixtures, bins["stock"])
    facts = verify(bins, args.fixtures)
    if not args.measure:
        print(json.dumps(facts, indent=2))
        return
    if not all((args.c, args.c_row, args.c_source, args.c_revision)):
        parser.error("--measure requires --c, --c-row, --c-source and --c-revision")
    provenance = base.describe(bins, MEDIA / "vive")
    control_build = str(bins["c"].parent.parent) + "/"
    provenance["binaries"]["c"]["path"] = str(bins["c"]).replace(control_build, "$CONTROL_BUILD/")
    provenance["sources"] = {"vive_public_app": SOURCE, "independent_c_row": args.c_revision,
                             "ffmpeg_library_release": LIBRARY, "ffmpeg": base.REVISION}
    provenance["commands"] = {arm: [str(x) for x in command(arm, arm, "INPUT", "PIXFMT", "/dev/null", arm != "plain")]
                              for arm in PROCESS_ARMS}
    for arm in ("vive", "c"):
        symbols = base.checked(["nm", "-gj", bins[arm]]).decode().splitlines()
        assert "_vive_hflip_row" in symbols
        provenance["binaries"][arm]["symbols"].append("_vive_hflip_row")
    objects = {"vive": args.vive.resolve().with_name("hflip_row.o"), "c": args.c_row.resolve()}
    row_bins = row_binaries(objects, args.fixtures)
    provenance["row_objects"] = {arm: {"path": str(path).replace(str(base.ROOT) + "/", ""),
                                         "bytes": path.stat().st_size} for arm, path in objects.items()}
    provenance["row_objects"]["c"]["path"] = str(objects["c"]).replace(control_build, "$CONTROL_BUILD/")
    result = {**provenance, "source_comparison": source_info(args.c_source, args.c_revision),
              "validation": facts, "seed": SEED}
    now = lambda: datetime.now(timezone.utc).isoformat()
    result["process_started_utc"] = now()
    process = process_measure(bins, args.fixtures)
    result["process_ended_utc"] = now()
    result["row_started_utc"] = now()
    rows = rows_measure(row_bins)
    result["row_ended_utc"] = now()
    result["process_wall_ns"] = summarize(process, PROCESS_ARMS, "wall_ns")
    result["direct_ns_per_row"] = summarize(rows, ("vive", "c"), "ns_per_row")
    result["design"] = {"process": "24 blocks per workload, each possible four-arm order once, warmed per arm/workload",
                        "kernel": "12 blocks per shape, six AB/six BA, preallocated rows; 8 MiB written per observation",
                        "quartiles": "inclusive quantiles; each paired ratio formed within workload and block"}
    args.measure.parent.mkdir(parents=True, exist_ok=True)
    for suffix, data in (("process", process), ("row", rows)):
        path = args.measure.with_name(args.measure.stem + "-" + suffix + ".tsv")
        save_rows(path, data)
        result[suffix + "_raw"] = path.name
    args.measure.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
