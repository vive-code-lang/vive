"""Qualify the registered optimal-table builder and public frame encoder."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, source, dest, extra=()):
    command = client_link(build)
    command[command.index("ffprobe_g")] = dest
    command[1:1] = ["-O2", "-I.", "-Isrc", "-I", HERE, HERE / source, *extra]
    subprocess.run(command, cwd=build, check=True)
    return dest


def matrix():
    for fmt in ("yuvj420p", "yuvj422p", "yuvj444p"):
        for reverse in (0, 1):
            for mode in (0, 1):
                for threads in (1, 3):
                    yield ("mjpeg", fmt, 45, 71, reverse, mode, threads, 0, 1), True
    for reverse in (0, 1):
        for height in (16, 17, 32):
            for strict in (-1, 0):
                yield ("amv", "yuvj420p", 33, height, reverse, 0, 1, strict, 0), height % 16 == 0 or strict < 0
    for codec in ("mjpeg", "amv"):
        yield (codec, "yuvj420p", 65501, 16, 0, 0, 1, 0, 0), False


def run(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    cc = client_link(stock)[0]
    original = work / "original-huffman.o"
    subprocess.run([cc, "-O2", "-I.", "-Isrc", "-Dff_mjpeg_encode_huffman_close=original_huffman",
                    "-Dff_mjpeg_encode_huffman_init=original_init", "-c", "src/libavcodec/mjpegenc_huffman.c",
                    "-o", original], cwd=stock, check=True)
    tables = client(vive, "huffman_check.c", work / "huffman-check", [original])
    table_result = subprocess.check_output([tables], text=True).strip()
    clients = [client(build, "frames.c", work / ("frames-" + name))
               for name, build in (("stock", stock), ("vive", vive))]

    def test(row):
        args, accepted = row
        pair = [subprocess.run([exe, *map(str, args)], capture_output=True, check=True) for exe in clients]
        assert pair[0].stdout == pair[1].stdout and pair[0].stderr == pair[1].stderr, args
        assert bool(pair[1].stdout) == accepted, (args, pair[1].stderr)
        return dict(args=args, bytes=len(pair[1].stdout),
                    packet_count=sum(line.startswith(b"packet ") for line in pair[1].stderr.splitlines()))

    with ThreadPoolExecutor() as pool:
        frames = list(pool.map(test, matrix()))
    return dict(tables=table_result, frames=frames)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    result = run(args.stock.resolve(), args.vive.resolve(), args.work.resolve())
    (args.work / "public.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["tables"])
    print(len(result["frames"]), "public configurations,",
          sum(row["packet_count"] for row in result["frames"]), "byte-identical packets")
