"""Compare the portable reconstruction callback trace and its registered video consumers."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "mpeg12"))
from check import source
from driver import compare


def cli(build, args):
    return subprocess.check_output([build / "ffmpeg", "-v", "error", *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    builds = (args.stock, args.candidate)
    print(f"{compare(HERE/'check.c', *builds)} native callback bytes matched", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        raw = root / "input.yuv"
        raw.write_bytes(source(176, 144, 2))
        for codec, fmt, options in (("h261", "h261", []), ("h263", "h263", []), ("h263p", "avi", []),
                                    ("mpeg4", "m4v", ["-bf", "2", "-flags", "+qpel"]),
                                    ("msmpeg4v2", "avi", []), ("msmpeg4v3", "avi", []), ("wmv2", "avi", []),
                                    ("flv", "flv", [])):
            stream = root / (codec + "." + fmt)
            enc = ["-f", "rawvideo", "-s", "176x144", "-pix_fmt", "yuv420p", "-r", "25", "-i", raw,
                   "-threads", "1", "-flags", "+bitexact", "-bitexact", "-c:v", codec, "-q:v", "8", "-frames:v", "6",
                   *options, "-f", fmt, "-"]
            a, b = (cli(build, enc) for build in builds)
            if a != b:
                raise SystemExit(f"{codec}: encoded packets differ")
            stream.write_bytes(a)
            for opts in (["-flags", "+bitexact"], ["-cpuflags", "0", "-lowres", "1", "-flags", "+bitexact"],
                         ["-skip_idct", "8", "-flags", "+bitexact"], ["-flags", "+bitexact+gray"]):
                dec = [*opts, "-threads", "1", "-i", stream, "-map", "0:v:0", "-f", "framemd5", "-"]
                a, b = (cli(build, dec) for build in builds)
                if a != b or sum(l[:1].isdigit() for l in a.splitlines()) != 6:
                    raise SystemExit(f"{codec}: different frames for {opts}")
            print(f"{codec}: six encoded packets and four decode configurations matched", flush=True)


if __name__ == "__main__":
    main()
