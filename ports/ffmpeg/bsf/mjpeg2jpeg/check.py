"""Compare the public AVI1-to-JFIF packet API and its post-close buffers."""
import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf.mjpegadump.check import SAMPLE, client, observe, packets

JFIF = bytes.fromhex("ffd8ffe000104a46494600010100000000000000")
INVALID = -1094995529


def skip(packet):
    if len(packet) < 12 or packet[:2] != b"\xff\xd8":
        return None
    offset = 2 if packet[2:4] != b"\xff\xe0" else int.from_bytes(packet[4:6], "big") + 4
    return offset if offset <= len(packet) else None


def check_header(packet, data):
    assert data[:24] == JFIF + bytes.fromhex("ffc401a2")
    at = 24
    for table, size in ((0,12),(1,12),(16,162),(17,162)):
        assert data[at] == table
        counts = data[at+1:at+17]
        codes = data[at+17:at+17+size]
        assert sum(counts) == size and len(set(codes)) == size
        if table < 16:
            assert codes == bytes(range(12))
        at += 17 + size
    assert at == 440 and data[at:] == packet[skip(packet):]


def cases(originals):
    for n in range(1,13):
        yield "short-"+str(n), [SAMPLE[:n], SAMPLE], None
    for offset in (0,1,2,3,4,5,6,7,8,12,16,240,255,256,65535):
        data = b"\xff\xd8\xff\xe0" + offset.to_bytes(2,"big") + b"k"*12
        yield "app0-"+str(offset), [data, SAMPLE], None
    for marker in (b"\xff\xd9",b"\xff\xdb",b"\xff\xe1",b"\xff\xda",b"\0\0"):
        yield "other-"+marker.hex(), [b"\xff\xd8"+marker+bytes(10), SAMPLE], None
    yield "bad-soi", [b"not JPEG at all", SAMPLE], None
    for fault in ("a1","p1"):
        yield "physical-"+fault, [SAMPLE, SAMPLE], fault
        yield "invalid-first-"+fault, [b"bad source", SAMPLE, SAMPLE], fault
    for name, group in originals.items():
        if group:
            yield name, group, None


def grade(stock, vive, work, samples, sanitize):
    work.mkdir(parents=True,exist_ok=True)
    executables = [work/"stock",work/"vive"]
    for product,exe in zip((stock,vive),executables):
        client(product,exe,sanitize,filter_name="mjpeg2jpeg")
    originals = {p.name:packets(stock/"ffprobe",p,4) for p in samples}
    counts = Counter()
    with gzip.open(work/"traces.jsonl.gz","wt") as raw:
        for name, group, fault in cases(originals):
            ops, accepted = [], []
            armed = fault is not None
            statuses = []
            for index, packet in enumerate(group):
                ops.append("S:"+packet.hex())
                if index == 0 and fault:
                    ops.append("!"+fault)
                valid = skip(packet) is not None
                if valid and armed:
                    armed = False
                    statuses.append(-12)
                elif valid:
                    accepted.append(packet)
                    statuses.append(0)
                else:
                    statuses.append(INVALID)
                ops.extend(["H","L"])
            runs = [observe(exe,ops,work/"operations") for exe in executables]
            assert runs[0] == runs[1], name
            stdout,stderr = runs[0]
            rows = [r.split(b"\t") for r in stdout.splitlines()]
            received = [r for r in rows if r[0] == b"P"]
            held = [r for r in rows if r[0] == b"T"]
            assert [r[1:11]+r[12:] for r in received] == [r[1:11]+r[12:] for r in held], name
            assert all(r[2:] == [b"1",b"1"] for r in rows if r[0] == b"D")
            assert [int(r[1]) for r in rows if r[0]==b"R"][1:-1] == statuses,name
            assert len(received) == len(accepted)
            payloads = [bytes.fromhex(r[-1].decode()) for r in received]
            for pkt,out in zip(accepted,payloads):
                check_header(pkt,out)
            counts.update(contexts=1, inputs=len(group), packets=len(received), held=len(held),
                          output_bytes=sum(map(len,payloads)), invalid=statuses.count(INVALID),
                          physical_enomem=statuses.count(-12))
            print(json.dumps(dict(case=name,output=stdout.decode(),log=stderr.decode())),file=raw)
    result=dict(**counts,original_packets={n:len(v) for n,v in originals.items()})
    (work/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--files",type=Path,nargs="+",required=True)
    p.add_argument("--sanitize",action="store_true")
    a=p.parse_args()
    grade(a.stock.resolve(),a.vive.resolve(),a.work.resolve(),a.files,a.sanitize)
