"""Exercise the original image probes on files, shortened headers and forged XWD geometry."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from imagepipe.build import PIPES
from upstream.avclient import client_link


def xwd(width, stride):
    header = bytearray(100)
    for offset, value in ((0, 100), (4, 7), (8, 2), (12, 8), (16, width), (20, 31),
                          (28, 1), (32, 32), (36, 1), (40, 32), (44, 8), (48, stride), (68, 8)):
        struct.pack_into(">I", header, offset, value)
    return bytes(header)


def scores(product, work, arm, records):
    executable = work / (arm + "-probes")
    link = client_link(product)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [executable, "-O2", "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc", HERE / "probe_client.c"]
    subprocess.run(link, cwd=product, check=True)
    data = b"".join(struct.pack("=II", PIPES.index(kind), len(value)) + value
                    for kind, value in records)
    args = [executable, *(name + "_pipe" for name in PIPES)]
    raw = subprocess.check_output(args, input=data)
    return [score for score, in struct.iter_unpack("=i", raw)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--image", action="append", default=[], metavar="FORMAT=FILE")
    parser.add_argument("--fixtures", type=Path)
    args = parser.parse_args()
    if args.fixtures:
        args.image.extend(f"{name}={next(iter(sorted((args.fixtures/name).iterdir())))}" for name in PIPES)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    records = [("xwd", xwd(31, 32)), ("xwd", xwd(1 << 29, 0)), ("xwd", xwd((1 << 29) - 1, 0))]
    for image in args.image:
        kind, path = image.split("=", 1)
        with Path(path).open("rb") as file:
            data = file.read(2200)
        for size in sorted({*range(min(len(data) + 1, 137)), len(data)}):
            records.append((kind, data[:size]))
    stock = scores(args.stock.resolve(), work, "stock", records)
    vive = scores(args.vive.resolve(), work, "vive", records)
    assert stock[:3] == [51, 51, 51] and vive[:3] == [51, 0, 0]
    assert stock[3:] == vive[3:]
    print(len(records), "registered probe scores, including two oversized XWD rows")
