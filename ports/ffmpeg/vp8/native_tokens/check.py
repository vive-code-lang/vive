"""Compare FFmpeg's registered VP8 macroblock readers against the stock decoder."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def decode(binary, sample, codec, threads, output):
    command = [binary, "-v", "error", "-xerror", "-threads", str(threads), "-thread_type", "slice",
               "-c:v", codec, "-i", sample, "-map", "0:v:0", "-noautoscale", "-fps_mode", "passthrough",
               "-c:v", "rawvideo", "-threads", "1", "-f", "rawvideo", "pipe:1"]
    with output.open("wb") as stream:
        attempt = subprocess.run(command, stdout=stream, stderr=subprocess.PIPE)
    if attempt.returncode:
        raise RuntimeError(f"{sample.name} failed with {attempt.returncode}: {attempt.stderr.decode()}")


def published_frames(output, reference):
    rows = reference.read_text().splitlines()
    with output.open("rb") as video:
        for row in rows:
            digest, filename = row.split()
            dimensions = re.search(r"-(\d+)x(\d+)-\d+\.i420$", filename)
            width, height = map(int, dimensions.groups())
            size = width * height + 2 * ((width + 1) // 2) * ((height + 1) // 2)
            frame = video.read(size)
            if len(frame) != size or hashlib.md5(frame).hexdigest() != digest:
                raise ValueError(f"decoded frame differs from {filename}")
        if video.read(1):
            raise ValueError(f"extra data after {reference}")
    return len(rows)


def compare(stock, checked, sample, codec, threads, scratch):
    control, candidate = scratch / "stock.yuv", scratch / "checked.yuv"
    decode(stock, sample, codec, threads, control)
    decode(checked, sample, codec, threads, candidate)
    subprocess.run(["cmp", control, candidate], check=True)
    size = candidate.stat().st_size
    if not size:
        raise ValueError(f"{sample} decoded no frames")
    row = {"sample": sample.name, "decoder": codec, "threads": threads, "bytes": size}
    reference = sample.with_suffix(sample.suffix + ".md5")
    if reference.exists():
        row["published_frames"] = published_frames(candidate, reference)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path, help="unmodified FFmpeg build directory")
    parser.add_argument("--checked", required=True, type=Path, help="registered FFmpeg build directory")
    parser.add_argument("--samples", required=True, type=Path, help="FFmpeg FATE sample root")
    parser.add_argument("--results", required=True, type=Path)
    args = parser.parse_args()
    vectors = sorted((args.samples / "vp8-test-vectors-r1").glob("*.ivf"))
    if not vectors:
        parser.error("the FATE VP8 test-vector directory contains no IVF streams")
    sign_bias = args.samples / "vp8/sintel-signbias.ivf"
    cases = [(f, "vp8", 1) for f in [*vectors, sign_bias]]
    cases.extend([(args.samples / "vp8-test-vectors-r1/vp80-00-comprehensive-002.ivf", "vp8", 4),
                  (args.samples / "vp7/potter-40.vp7", "vp7", 1),
                  (args.samples / "webp/rgb_q80.webp", "webp", 1),
                  (args.samples / "webp/rgba_q80.webp", "webp", 1)])
    imports = {}
    for arm, directory in [("stock", args.stock), ("checked", args.checked)]:
        names = subprocess.check_output(["nm", "-u", directory / "libavcodec/vp8.o"], text=True)
        imports[arm] = sorted(re.findall(r"\b_?(vive_vp8_native_(?:mb_header|inter_mvs|mb_coefficients))\b", names))
    expected = ["vive_vp8_native_inter_mvs", "vive_vp8_native_mb_coefficients", "vive_vp8_native_mb_header"]
    if imports["stock"] or imports["checked"] != expected:
        raise ValueError(f"wrong registered decoder objects: {imports}")
    with tempfile.TemporaryDirectory() as scratch:
        rows = [compare(args.stock / "ffmpeg", args.checked / "ffmpeg", *case, Path(scratch))
                for case in cases]
    result = {"decoder_object": "libavcodec/vp8.o", "imports": imports, "comparisons": rows,
              "cases": len(rows), "bytes": sum(row["bytes"] for row in rows)}
    args.results.write_text(json.dumps(result, indent=2) + "\n")
    print(f'{result["cases"]} bit-exact decodes, {result["bytes"]} output bytes')


if __name__ == "__main__":
    main()
