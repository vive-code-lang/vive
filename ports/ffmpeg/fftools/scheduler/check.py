"""Exercise FFmpeg's registered scheduler across shared and independent streams."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def check(stock, candidate):
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        frames = bytes((i * 13 + (i >> 8)) & 255 for i in range(16 * 16 * 3 * 20))
        (work / "in.rgb").write_bytes(frames)
        infile = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "16x16",
                  "-framerate", "5", "-i", "in.rgb"]
        raw = ["-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo"]
        cases = [
            ("copy", [*infile, "-c", "copy", "-f", "rawvideo", "out.raw"], ["out.raw"]),
            ("filter", [*infile, "-vf", "hflip,vflip", *raw, "out.raw"], ["out.raw"]),
            ("fanout", [*infile, "-map", "0:v", "-vf", "hflip", *raw, "left.raw",
                        "-map", "0:v", "-vf", "vflip", "-frames:v", "3", *raw, "right.raw"],
             ["left.raw", "right.raw"]),
            ("independent", [*infile, *infile, "-map", "0:v", "-map", "1:v", "-c", "copy",
                             "-f", "rawvideo", "out.raw"], ["out.raw"]),
            ("seek-flush", ["-stream_loop", "1", *infile, "-vf", "hflip", *raw, "out.raw"], ["out.raw"]),
        ]
        for name, args, outputs in cases:
            def run(tool):
                for output in outputs:
                    (work / output).unlink(missing_ok=True)
                process = subprocess.run([tool, "-nostdin", "-v", "error", "-y", *args],
                                         cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                if process.returncode:
                    raise RuntimeError((name, tool, process.returncode, process.stderr.decode()))
                return [(work / output).read_bytes() for output in outputs]
            expected = run(stock)
            received = run(candidate)
            if received != expected or not all(expected):
                raise ValueError(f"Output mismatch in {name}")
            print(name, [len(data) for data in received], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve())
