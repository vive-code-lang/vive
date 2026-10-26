"""Time the registered stock and Vive FFmpeg QOI codecs on identical RGBA frames."""
import argparse
from collections import defaultdict
import csv
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from qoi_upstream_check import link_line, RELEASE, REVISION, OUT

SIZES = ((128, 96, 512), (512, 384, 32))
CONTENTS = ("noisy-reference", "repeating-rgba")
DIRECTIONS = ("encode", "decode")
BLOCKS = 12
SEED = 81511


def capture(args, **kw):
    return subprocess.check_output([str(v) for v in args], **kw)


def harness(build, temp, name):
    link = link_line(build)
    obj, exe = temp / (name + ".o"), temp / name
    capture([link[0], "-std=c11", "-O3", "-I", (build / "src").resolve(), "-I", build,
             "-x", "c", "-c", HERE / "qoi_timing.h", "-o", obj])
    link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    pos = link.index("ffmpeg_g")
    link[pos:pos+1] = [str(exe), str(obj)]
    capture(link, cwd=build)
    return exe


def pixels(w, h, kind, reference):
    if kind == "repeating-rgba":
        palette = (b"\x09\x1e\x40\xff", b"\x0d\x21\x45\xff", b"\x5b\xc2\xab\x70", b"\xff\xc0\x10\xff")
        return b"".join(palette[((x // 48) + (y // 9)) % 4] for y in range(h) for x in range(w))
    header, src = reference.read_bytes().split(b"\n255\n", 1)
    assert header.splitlines()[0] == b"P6" and header.splitlines()[-1] == b"256 256" and len(src) == 256 * 256 * 3
    # Bilinear resampling with integer weights, plus fixed-seed common-channel noise.
    noise = random.Random(SEED)
    out = bytearray()
    for y in range(h):
        iy, fy = divmod(y * 255 * 256 // (h - 1), 256)
        for x in range(w):
            ix, fx = divmod(x * 255 * 256 // (w - 1), 256)
            lx, rx = ix * 3, min(255, ix + 1) * 3
            top, bottom = iy * 768, min(255, iy + 1) * 768
            delta = noise.randrange(-3, 4)
            for c in range(3):
                a = src[top + lx + c] * (256 - fx) + src[top + rx + c] * fx
                b = src[bottom + lx + c] * (256 - fx) + src[bottom + rx + c] * fx
                sample = (a * (256 - fy) + b * fy + 32768) // 65536 + delta
                out.append(max(0, min(255, sample)))
            out.append(255)
    return bytes(out)


def corpus(builds, temp):
    result = {}
    for name in CONTENTS:
        for w, h, count in SIZES:
            rgba = pixels(w, h, name, builds["stock"] / "src/tests/reference.pnm")
            raw = temp / f"{name}-{w}.rgba"
            raw.write_bytes(rgba)
            args = ["-v", "error", "-f", "rawvideo", "-pixel_format", "rgba", "-video_size", f"{w}x{h}",
                    "-i", "pipe:0", "-frames:v", "1", "-c:v", "qoi", "-f", "image2pipe", "pipe:1"]
            stock, vive = (capture([build / "ffmpeg", *args], input=rgba) for build in builds.values())
            assert stock == vive, "timing corpus differs in compressed choices"
            packet = raw.with_suffix(".qoi")
            packet.write_bytes(stock)
            result[name, w, h] = raw, packet, count, len(stock)
    return result


def table(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def summarize(rows):
    data = defaultdict(lambda: defaultdict(dict))
    for row in rows:
        key = (row["content"], row["width"], row["height"], row["direction"])
        data[key][row["block"]][row["implementation"]] = row["elapsed_ns"] / row["frames"]
    result = []
    for (name, w, h, direction), blocks in sorted(data.items()):
        assert len(blocks) == BLOCKS
        stock, vive = ([x[impl] for x in blocks.values()] for impl in ("stock", "vive"))
        ratios = sorted(b / a for a, b in zip(stock, vive))
        result.append(dict(content=name, width=w, height=h, direction=direction,
                           stock_median_ms=round(statistics.median(stock) * 1e-6, 4),
                           vive_median_ms=round(statistics.median(vive) * 1e-6, 4),
                           vive_over_stock=round(statistics.median(ratios), 4),
                           ratio_orderstat_3=round(ratios[2], 4), ratio_orderstat_10=round(ratios[9], 4)))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, default=OUT / "stock")
    p.add_argument("--vive-build", type=Path, default=OUT / "vive")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--codec-revision", help="Record the revision of the measured Vive QOI codec.")
    args = p.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    builds = {"stock": args.stock_build.resolve(), "vive": args.vive_build.resolve()}
    rows = []
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        exes = {name: harness(build, temp, name) for name, build in builds.items()}
        inputs = corpus(builds, temp)
        cases = [(name, w, h, direction) for name, w, h in inputs for direction in DIRECTIONS]
        rng = random.Random(SEED)
        orders = {}
        for case in cases:
            orders[case] = [False, True] * (BLOCKS // 2)
            rng.shuffle(orders[case])
        for block in range(BLOCKS):
            rng.shuffle(cases)
            for case in cases:
                name, w, h, direction = case
                raw, packet, frames, size = inputs[name, w, h]
                sequence = ("vive", "stock") if orders[case][block] else ("stock", "vive")
                for position, impl in enumerate(sequence, 1):
                    elapsed = int(capture([exes[impl], direction, w, h, raw, packet, frames]))
                    rows.append(dict(block=block + 1, position=position, content=name, width=w, height=h,
                                     direction=direction, implementation=impl, frames=frames,
                                     packet_bytes=size, elapsed_ns=elapsed))
            table(args.out / "timings.tsv", rows)
            print(f"block {block + 1}/{BLOCKS}", flush=True)
        table(args.out / "summary.tsv", summarize(rows))
    system = platform.system()
    if system == "Darwin":
        cpu = capture(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    elif system == "Linux":
        cpu = next((line.partition(":")[2].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                    if line.startswith("model name")), platform.machine())
    else:
        cpu = platform.processor()
    affinity = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else "unrestricted"
    linked = [arg for arg in link_line(builds["vive"]) if arg.startswith("-lvive_")]
    config = (builds["stock"] / "ffbuild/config.mak").read_text().splitlines()
    cc = next(line.removeprefix("CC=") for line in config if line.startswith("CC="))
    data = dict(ffmpeg_release=RELEASE, ffmpeg_source_revision=REVISION, qoi_codec_source_revision=args.codec_revision,
                cpu=cpu, system=system,
                os=platform.mac_ver()[0] if system == "Darwin" else platform.release(), machine=platform.machine(),
                cc=capture([cc, "--version"], text=True).splitlines()[0], stock_cflags=next(line.partition("=")[2] for line in config if line.startswith("CFLAGS=")),
                vive_kernel_cflags="-std=c11 -O3 -fPIC", blocks=BLOCKS, schedule_seed=SEED,
                cases=[{"width": w, "height": h, "frames_per_sample": f} for w, h, f in SIZES],
                contents=list(CONTENTS), directions=list(DIRECTIONS), output="RGBA", clock="CLOCK_MONOTONIC",
                host_affinity=affinity, linked_vive_archives=linked, codec_threads=1, warmups_per_sample=3, compressed_bytes_match=True,
                preflight="Before each sample compare full encoded packet or every decoded RGBA row",
                timed="AVCodec send and receive, output packet/frame unref; excludes input preparation, initialization and byte comparison")
    (args.out / "metadata.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
