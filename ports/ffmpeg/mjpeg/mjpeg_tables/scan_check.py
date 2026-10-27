"""Compare registered JPEG marker, scan cursor, bit buffer and padding on exact inputs."""
import argparse
import gzip
import itertools
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from bsf.mjpegadump.check import packets
from upstream.avclient import client_link


def cases(probe, originals):
    alphabet = (0, 0x7f, 0xbf, 0xc0, 0xd0, 0xd7, 0xfe, 0xff)
    for n in range(5):
        for items in itertools.product(alphabet, repeat=n):
            yield 0, bytes(items)
    for tag in range(256):
        for offset in (0, 1, 7, 8, 15, 16, 31, 32):
            data = b"Z"*offset + bytes((255, 255, tag)) + b"end\xff"
            yield 0, data
            yield 1, data
    for path in originals:
        for packet in packets(probe, path, 8):
            yield 0, packet
            yield 2, packet
            if path.suffix.lower() == ".jls":
                yield 1, packet
            sos = packet.find(b"\xff\xda")
            if 0 <= sos <= len(packet)-4:
                start = sos + 2 + int.from_bytes(packet[sos+2:sos+4], "big")
                if start <= len(packet):
                    yield 0, packet[start:]
                    if path.suffix.lower() == ".jls":
                        yield 1, packet[start:]
    for payload in (b"", b"\xff", b"\x10\xff\xd0", bytes(range(256))):
        yield 3, payload


def inspect(product, source, rows, exe, sanitize, obj=None, archive=None):
    link = client_link(product)
    link[link.index("ffprobe_g")] = str(exe)
    link[1:1] = [*(SAN if sanitize else ()), "-I.", "-Isrc", str(HERE/"scan_client.c")]
    if obj:
        link.insert(link.index("-lavcodec"), str(obj))
    if archive:
        link[link.index("-lvive_mjpeg_tables")] = str(archive)
    subprocess.run(link, cwd=product, check=True)
    data = subprocess.check_output([exe, source])
    at = 0
    emitting = consumed = markers = refusals = 0
    for mode, payload in rows:
        tag, used, rc, cursor = struct.unpack_from("<4i", data, at)
        at += 16
        assert 0 <= used <= len(payload) and 0 <= cursor <= len(payload)
        markers += tag >= 0
        consumed += cursor
        if rc:
            assert mode == 3 and rc == -12
            refusals += 1
        else:
            bits, borrowed = struct.unpack_from("<2i", data, at)
            assert borrowed == (mode == 2)
            size = (bits+7)//8
            emitting += size
            at += 8+size
    assert at == len(data)
    return data, dict(cases=len(rows), marker_hits=markers, scan_bytes_consumed=consumed,
                      bitstream_bytes=emitting, physical_alloc_failures=refusals, trace_bytes=len(data))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","work"):
        p.add_argument("--"+name, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    w = a.work.resolve()
    w.mkdir(parents=True)
    rows = list(cases(a.stock.resolve()/"ffprobe", a.files))
    stream = w/"input.bin"
    with stream.open("wb") as f:
        for mode, data in rows:
            f.write(struct.pack("<BI", mode, len(data))+data)
    results = []
    for name, build in (("stock", a.stock), ("vive", a.vive)):
        trace, summary = inspect(build.resolve(), stream, rows, w/name, a.sanitize)
        with gzip.open(w/(name+".gz"), "wb") as f:
            f.write(trace)
        results.append((trace, summary))
    assert results[0] == results[1]
    (w/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(summary)
