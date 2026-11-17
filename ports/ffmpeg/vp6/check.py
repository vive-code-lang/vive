"""Compare VP6 AVCodec packet histories, retained frames and decoded pixels against stock."""
import argparse
import filecmp
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link

STUDY = HERE.parents[2] / "benchmarks/studies/ffmpeg/reservation_products/video/vp6"


def build_client(build, output):
    cmd = client_link(build)
    cmd[cmd.index("-o") + 1] = output
    subprocess.run([cmd[0], "-I.", "-Isrc", STUDY / "registered.c", *cmd[1:]], cwd=build, check=True)
    return output


def unpack(path):
    data = path.read_bytes()
    start = 16 + struct.unpack_from("<I", data, 12)[0]
    packets = []
    at = start
    while at < len(data):
        size, flags = struct.unpack_from("<II", data, at)
        at += 8
        packets.append((flags, data[at:at+size]))
        at += size
    return data[:start], packets


def recovery(path, output):
    header, records = unpack(path)
    flags, packet = records[0]
    first, rest = packet[0], packet[1]
    shape_at = 2 + (2 if first & 1 or not (rest & 6) else 0)
    cases = [packet, bytes([first | 128]) + packet[1:], packet[:1],
             packet[:1] + bytes([248 | (rest & 7)]) + packet[2:],
             packet[:shape_at] + bytes(2) + packet[shape_at+2:]]
    with output.open("wb") as f:
        f.write(header)
        for damaged in cases:
            for data in (damaged, packet):
                f.write(struct.pack("<II", len(data), flags))
                f.write(data)
    return len(cases) * 2


def run_history(client, tape, count, skip, flush, output):
    with output.open("wb") as pixels:
        proc = subprocess.run([client, "decode", tape, str(skip), "0", str(count), str(flush)],
                              stdout=pixels, stderr=subprocess.PIPE)
    return proc.returncode, re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ context", proc.stderr)


def check(stock, vive, samples, work):
    work.mkdir(parents=True, exist_ok=True)
    clients = (build_client(stock, work / "stock"), build_client(vive, work / "vive"))
    names = (("vp6", "interlaced32x32.avi"), ("vp6", "interlaced32x64.avi"),
             ("flash-vp6", "clip1024.flv"), ("flash-vp6", "300x180-Scr-f8-056alpha.flv"),
             ("ea-vp6", "SmallRing.vp6"), ("ea-vp6", "g36.vp6"))
    observations = byte_count = 0
    for folder, name in names:
        tape = work / (name + ".bin")
        subprocess.run([clients[0], "dump", samples / folder / name, tape], check=True)
        _, packets = unpack(tape)
        histories = [(tape, len(packets), 0, -1)]
        if "alpha" in name:
            histories.append((tape, len(packets), 1, 1))
        if name == "interlaced32x32.avi":
            damaged = work / "recovery.bin"
            histories.append((damaged, recovery(tape, damaged), 0, -1))
        for source, count, skip, flush in histories:
            outputs = (work / "stock.raw", work / "vive.raw")
            traces = [run_history(c, source, count, skip, flush, out) for c, out in zip(clients, outputs)]
            if traces[0][0] or traces[0] != traces[1] or not filecmp.cmp(*outputs, shallow=False):
                raise ValueError(f"{source.name} differs for skip={skip}, flush={flush}")
            observations += 1
            byte_count += outputs[0].stat().st_size
    print(f"Matched {observations} public VP6 histories and {byte_count} decoded bytes.")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    for n in ("stock", "vive", "samples", "work"):
        args.add_argument("--" + n, required=True, type=Path)
    a = args.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.samples.resolve(), a.work.resolve())
