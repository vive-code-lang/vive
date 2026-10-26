"""Qualify the standalone PAM command against pinned FFmpeg and authored pixels."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import Stock, fmt, header, raster, samples, wire


def check(cli, stock, work):
    layouts = [(1, 1), *((d, m) for d in range(1, 5) for m in (255, 65535))]
    for depth, maximum in layouts:
        w, h = 13, 3
        values = samples(w * h * depth, maximum)
        pixels = raster(w, h, depth, maximum, values)
        packet = header(w, h, depth, maximum) + wire(values, maximum)
        layout = fmt(depth, maximum)
        assert stock.encode(pixels, w, h, layout) == packet
        path = work / "image.pam"
        path.write_bytes(packet)
        for input_name, data in [(path, None), ("pipe:0", packet)]:
            args = [str(cli), "-v", "error", "-f", "image2pipe", "-i", str(input_name),
                    "-pix_fmt", layout, "-f", "rawvideo", "pipe:1"]
            assert subprocess.run(args, input=data, capture_output=True, check=True).stdout == pixels
        encoded = subprocess.run([str(cli), "-f", "rawvideo", "-pix_fmt", layout, "-video_size",
                                  f"{w}x{h}", "-i", "pipe:0", "-c:v", "pam", "-f", "image2pipe",
                                  "pipe:1"], input=pixels, capture_output=True, check=True)
        assert encoded.stdout == packet
    dest = work / "keep.raw"
    dest.write_bytes(b"untouched")
    refused = subprocess.run([str(cli), "-y", "-f", "image2pipe", "-c:v", "pam", "-i", "pipe:0",
                              "-f", "rawvideo", str(dest)], input=packet[:-1], capture_output=True)
    assert refused.returncode != 0 and not refused.stdout and dest.read_bytes() == b"untouched"
    return {"stock_banner": stock.version, "layouts": [fmt(*k) for k in layouts],
            "file_and_pipe_decodes": 2 * len(layouts), "stock_identical_encodes": len(layouts),
            "refused_short_image_preserves_destination": True}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cli", required=True, type=Path)
    ap.add_argument("--stock-build", required=True, type=Path)
    ap.add_argument("--report", type=Path)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        results = check(args.cli.resolve(), Stock(args.stock_build.resolve(), work), work)
    if args.report:
        args.report.write_text(json.dumps(results, indent=2) + "\n")
    print("Nine PAM layouts matched stock on encode and matched authored pixels from a file or pipe.")

