"""Cross-check PNG and QOI selection in the same standalone image command."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fixtures import verify_reference
from png_check import SIGNATURE, chunk
from qoi_check import original
from reference import CACHE, REVISION


def decode(cli, source, dest, codec=None, overwrite=True):
    return [cli, *(["-y"] if overwrite else []), "-f", "image2pipe",
            *(["-c:v", codec] if codec else []), "-i", source, "-pix_fmt", "rgba",
            "-f", "rawvideo", dest]


def check(cli, stock, samples, tmp):
    banner = verify_reference(stock)[0]
    # A solid PNG is much smaller than a QOI packet covering the same pixels.
    width = 512
    header = struct.pack(">IIBBBBB", width, width, 8, 2, 0, 0, 0)
    png = SIGNATURE + chunk(b"IHDR", header) + chunk(b"IDAT", zlib.compress(
        bytes(width * (1 + width * 3)))) + chunk(b"IEND", b"")
    pixels = b"\0\0\0\xff" * (width * width)
    assert len(png) < width * width // 62
    mistaken_suffix = tmp / "pixels.qoi"
    mistaken_suffix.write_bytes(png)
    assert subprocess.check_output(decode(cli, mistaken_suffix, "-")) == pixels

    qoi_files = sorted(samples.glob("*.qoi"))
    assert len(qoi_files) == 13
    for source in qoi_files:
        expected = original(source, stock)
        assert subprocess.check_output(decode(cli, source, "-")) == expected
        assert subprocess.check_output(decode(cli, "-", "-", "qoi"), input=source.read_bytes()) == expected
        w, h = struct.unpack_from(">II", source.read_bytes(), 4)
        packet = tmp / "roundtrip.qoi"
        subprocess.run([cli, "-y", "-f", "rawvideo", "-pix_fmt", "rgba", "-video_size",
                        f"{w}x{h}", "-i", "-", "-c:v", "qoi", "-f", "image2pipe", packet],
                       input=expected, check=True)
        assert original(packet, stock) == expected

    sentinel = b"previous contents"
    dest = tmp / "existing.rgba"
    dest.write_bytes(sentinel)
    for wrong, data in (("png", qoi_files[0].read_bytes()), ("qoi", png)):
        for output in (dest, "-"):
            run = subprocess.run(decode(cli, "-", output, wrong), input=data, capture_output=True)
            assert run.returncode > 0 and not run.stdout and dest.read_bytes() == sentinel
    no_overwrite = subprocess.run(decode(cli, mistaken_suffix, dest, overwrite=False), capture_output=True)
    assert no_overwrite.returncode > 0 and not no_overwrite.stdout and dest.read_bytes() == sentinel
    same = subprocess.run(decode(cli, mistaken_suffix, mistaken_suffix), capture_output=True)
    assert same.returncode > 0 and not same.stdout and mistaken_suffix.read_bytes() == png
    return {"ffmpeg_revision": REVISION, "stock_banner": banner,
            "qoi_fate_images": [p.name for p in qoi_files],
            "qoi_checks_per_image": ["automatic file decode", "explicit pipe decode",
                                     "Vive encode, stock FFmpeg decode"],
            "automatic_png_with_qoi_suffix": {"input_bytes": len(png), "raw_bytes": len(pixels)},
            "explicit_wrong_codec_refusals": 4, "existing_output_preserved": True,
            "same_input_output_preserved": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--reference", type=Path, default=CACHE / "vive-qoi-substitution/stock/ffmpeg")
    parser.add_argument("--qoi-samples", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    samples = args.qoi_samples or args.reference.parent / "tests/data/images/qoi"
    with tempfile.TemporaryDirectory(prefix="vive-image-cli-") as tmp:
        result = check(args.cli, args.reference, samples, Path(tmp))
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(result['qoi_fate_images'])} QOI cross-decodes, compressed PNG, codec selection and output refusals passed")


if __name__ == "__main__":
    main()
