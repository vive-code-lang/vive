"""Compare both A/53 ABIs and caption-bearing decoded AVC frames with the pinned FFmpeg."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check(stock, vive, stream):
    data = []
    for build in (stock, vive):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "a53-client"],
                       cwd=build, check=True)
        data.append(subprocess.check_output([build / "a53-client"]))
    if data[0] != data[1]:
        failing = next(i for i, (a, b) in enumerate(zip(data[0].splitlines(), data[1].splitlines()))
                       if a != b)
        raise AssertionError(f"A/53 ABI output differs at observation {failing}")
    imports = subprocess.check_output(["nm", "-u", vive / "libavcodec/atsc_a53.o"], text=True)
    for name in ("a53_allocation", "a53_write", "a53_read"):
        assert "vive_" + name in imports, name
    if stream:
        # Prefix a registered caption SEI before the first AVC VCL NAL. Its
        # presence in decoded frame side data proves this exercises the reader.
        import re
        raw = stream.read_bytes()
        pos = next(m.start() for m in re.finditer(b"\x00\x00(?:\x00)?\x01", raw)
                   if raw[m.end()] & 31 in (1, 5))
        sei = bytes.fromhex("00000106040eb5003147413934034100fc8080ff80")
        bitstream = raw[:pos] + sei + raw[pos:]
        command = ["-v", "error", "-f", "h264", "-show_frames", "-of", "json", "-i", "pipe:0"]
        frames = [subprocess.check_output([b / "ffprobe", *command], input=bitstream) for b in (stock, vive)]
        assert b"Closed Captions" in frames[0] and frames[0] == frames[1]
    print(f"{len(data[0].splitlines())} matching A/53 public ABI observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("--avc", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.avc)
