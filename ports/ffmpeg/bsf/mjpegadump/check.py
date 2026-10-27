"""Compare the public MJPEG-A filter's directory bytes, packet properties, and ownership."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.annexb_build import SAN
from bsf.mpeg4_unpack.check import ffdata
from upstream.avclient import client_link

NAMES = ("av_new_packet", "av_packet_copy_props", "av_fast_realloc", "av_reallocp")
SOS = b"\xff\xda\0\x08abcde\0"
SAMPLE = b"\xff\xd8\xff\xdb\0\x07abcde\xff\xc4\0\x04xy\xff\xc0\0\x03z" + SOS + b"\xff\xd9"


def expected(packet):
    dqt = dht = sof = 0
    for i in range(len(packet) - 1):
        if packet[i] != 255:
            continue
        tag = packet[i + 1]
        offset = i + 46
        if tag == 219:
            dqt = offset
        elif tag == 196:
            dht = offset
        elif tag == 192:
            sof = offset
        elif tag == 218:
            field = len(packet) + 44
            scan_end = offset + int.from_bytes(packet[i+2:i+4].ljust(2, b"\0"), "big")
            header = struct.pack(">HHHI4s8I", 0xffd8, 0xffe1, 42, 0, b"mjpg", field, field,
                                 0, dqt, dht, sof, offset, scan_end)
            return header + packet[2:]
        elif tag == 225 and packet[i+8:i+12] == b"mjpg":
            return packet
    return None


def client(product, output, sanitize, provider=None, registration=None, filter_name="mjpegadump"):
    link = client_link(product)
    link[link.index("ffprobe_g")] = str(output)
    if provider:
        link[link.index("-lvive_" + filter_name)] = str(provider)
    if registration:
        link.insert(link.index("-lavcodec"), str(registration))
    subprocess.run([link[0], *(SAN if sanitize else []), '-DFILTER_NAME="' + filter_name + '"',
                    "-I.", "-Isrc", HERE / "client.c",
                    *["-Wl,--wrap=" + name for name in NAMES], *link[1:]], cwd=product, check=True)


def observe(exe, args, script):
    script.write_text("\n".join(["", "R", *args, "E", "R", "X", "T", "U", "L"]) + "\n")
    proc = subprocess.run([exe, script], capture_output=True, check=True)
    stderr = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ context", proc.stderr)
    return proc.stdout, stderr


def packets(probe, source, limit):
    command = [probe, "-v", "error", "-select_streams", "v:0", "-read_intervals", "%+#" + str(limit),
               "-show_packets", "-show_data", "-show_entries", "packet=data", "-of", "json", source]
    data = json.loads(subprocess.check_output(command))
    return [ffdata(row["data"]) for row in data.get("packets", [])]


def cases(originals):
    yield "directory", [SAMPLE, expected(SAMPLE), SAMPLE], None
    for n in (0, 1, 2, 6, 7, 8, 15, 16, 17, 32, 63, 64):
        prefix = b"\x12" * n
        for name, suffix in (("missing", b"\xff"), ("zero", b"\xff\xda"),
                             ("one", b"\xff\xda\x81"), ("two", b"\xff\xda\x83\x12"),
                             ("repeated", b"\xff\xdb\xff\xc4\xff\xc0\xff\xdb" + SOS),
                             ("overlap", b"\xff\xff\xc0\xff\xff" + SOS)):
            yield name + "-" + str(n), [prefix + suffix, SAMPLE], None
    for n in range(7):
        yield "partial-mjpg-" + str(n), [b"\xff\xe1" + b"z"*6 + b"mjpgzz"[:n], SAMPLE], None
    yield "multiple-app1", [b"\xff\xe1" + bytes(6) + b"other" + b"\xff\xe1" + bytes(6) + b"mjpg", SAMPLE], None
    for fault in ("a1", "p1"):
        for name, data in (("new", SAMPLE), ("already", expected(SAMPLE)), ("missing", b"none")):
            yield "refused-" + fault + "-" + name, [data, SAMPLE], fault
    for name, data in originals.items():
        if data:
            yield name, data, None


def grade(stock, checked, work, samples, sanitize):
    work.mkdir(parents=True, exist_ok=True)
    executables = [work / "stock", work / "vive"]
    for product, exe in zip((stock, checked), executables):
        client(product, exe, sanitize)
    originals = {f.name: packets(stock / "ffprobe", f, 4) for f in samples}
    totals = Counter()
    with gzip.open(work / "outputs.jsonl.gz", "wt") as out:
        for name, group, fault in cases(originals):
            ops = []
            targets = []
            for i, data in enumerate(group):
                ops.append("S:" + data.hex())
                if i == 0 and fault:
                    ops.append("!" + fault)
                predicted = expected(data)
                if predicted is not None and not (i == 0 and fault):
                    targets.append(predicted)
                ops.extend(["H", "L"])
            observations = [observe(exe, ops, work / "input") for exe in executables]
            assert observations[0] == observations[1], name
            stdout, stderr = observations[0]
            rows = [line.split(b"\t") for line in stdout.splitlines()]
            received = [r for r in rows if r[0] == b"P"]
            held = [r for r in rows if r[0] == b"T"]
            assert [bytes.fromhex(r[-1].decode()) for r in received] == targets, name
            assert [r[1:11] + r[12:] for r in received] == [r[1:11] + r[12:] for r in held], name
            assert all(r[2:] == [b"1",b"1"] for r in rows if r[0] == b"D")
            if fault:
                assert [b"R",b"-1094995529",b"1"] in rows, name
            totals.update(contexts=1, input_packets=len(group), output_packets=len(received),
                          held=len(held), bytes=sum(map(len, targets)), physical_refusals=bool(fault))
            print(json.dumps(dict(case=name, stdout=stdout.decode(), stderr=stderr.decode())), file=out)
    result = dict(**totals, original_packet_counts={k:len(v) for k,v in originals.items()})
    (work / "summary.json").write_text(json.dumps(result, indent=2)+"\n")
    print(result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","work"):
        p.add_argument("--"+name,type=Path, required=True)
    p.add_argument("--files",type=Path,nargs="+",required=True)
    p.add_argument("--sanitize",action="store_true")
    a = p.parse_args()
    grade(a.stock.resolve(), a.vive.resolve(), a.work.resolve(), a.files, a.sanitize)
