"""Compare the original MJPEG decoder's cursor, table state and VLC replacements after each marker."""
import argparse
import gzip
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


def segment(body):
    return struct.pack(">H", len(body)+2) + body


def markers(packet):
    at = 0
    while at < len(packet):
        at = packet.find(b"\xff",at)
        if at < 0 or at+1 >= len(packet):
            return
        tag = packet[at+1]
        if tag == 255:
            at += 1
            continue
        at += 2
        if tag in (0,1,216,217) or 208 <= tag <= 215:
            continue
        if at+2 > len(packet):
            return
        length = int.from_bytes(packet[at:at+2],"big")
        if length < 2 or at+length > len(packet):
            return
        if tag in (219,196):
            yield (1 if tag == 219 else 2, 0, packet[at:at+length])
        at += length


def cases(originals):
    for name,group in originals.items():
        for k,packet in enumerate(group):
            rows = list(markers(packet))
            if rows:
                yield name+"-"+str(k),rows
    for length in (0,1,2,3,12,17,18,64,65,66,67,129,130,131,65535):
        for cut in (0,1,2,3,17,66,130):
            wire = (struct.pack(">H",length) + bytes([1])*128)[:cut]
            yield f"declared-{length}-{cut}",[(1,0,wire),(2,0,wire)]
    for width in (1,2):
        for idx in range(4):
            selector = (width-1)*16+idx
            values = [(n*1021+17) % (1 << (8*width)) for n in range(64)]
            for zero in (None,0,1,8,63):
                table = values.copy()
                if zero is not None:
                    table[zero] = 0
                body = bytes([selector])+b"".join(v.to_bytes(width,"big") for v in table)
                for explode in (0,1):
                    yield f"q-{width}-{idx}-{zero}-{explode}", [
                        (1,explode,segment(body+body)),(1,explode,segment(body+b"trailer"))]
    for tag in (4,15,20,32,128,255):
        yield "quant-bad-selector-"+str(tag),[(1,0,segment(bytes([tag])+bytes(128)))]
    for klass in (0,1):
        for idx in range(4):
            seed = bytes([16*klass+idx]) + bytes([0,1,0,2]+[0]*12) + bytes([17,31,0])
            for i,total in enumerate((0,1,2,3,12,162,255,256,257,300)):
                counts = bytes(14)+bytes([max(0,total-255),min(255,total)])
                values = bytes((j*17+3)%256 for j in range(total))
                body = bytes([16*klass+idx]) + counts + values
                yield f"h-{klass}-{idx}-{total}",[(2,0,segment(seed)),(2,0,segment(body)),
                    (2,0,segment(seed+body[:-1])),(2,0,segment(seed[:i]))]
    for tag in (4,15,20,31,32,255):
        yield "huff-bad-selector-"+str(tag),[(2,0,segment(bytes([tag])+bytes(16)))]


def build(product, exe, sanitize, override=None, provider=None):
    link=client_link(product)
    link[link.index("ffprobe_g")]=str(exe)
    link[1:1]=[*(SAN if sanitize else ()), "-I.", "-Isrc", str(HERE/"marker_client.c")]
    if override:
        link.insert(link.index("-lavcodec"),str(override))
    if provider:
        link[link.index("-lvive_mjpeg_tables")] = str(provider)
    subprocess.run(link,cwd=product,check=True)


def grade(stock, checked, originals, work, sanitize, bounded_length):
    work.mkdir(parents=True,exist_ok=True)
    inputs = {p.name:packets(stock/"ffprobe",p,4) for p in originals}
    groups, records = [], []
    for name, rows in cases(inputs):
        groups.append(dict(name=name,first=len(records),count=len(rows)))
        records.extend(rows)
    stream = work/"markers.bin"
    with stream.open("wb") as f:
        for group in groups:
            f.write(bytes(6))
            for kind,explode,body in records[group["first"]:group["first"]+group["count"]]:
                f.write(struct.pack("<BBI",kind,explode,len(body))+body)
    (work/"groups.json").write_text(json.dumps(groups,indent=2)+"\n")
    observed=[]
    for name,product in (("stock",stock),("vive",checked)):
        exe=work/(name+"-markers")
        build(product,exe,sanitize)
        raw=work/(name+"-raw.bin")
        result=subprocess.run([exe,stream,raw],capture_output=True,check=True)
        with gzip.open(work/(name+"-trace.gz"),"wb") as f:
            f.write(result.stdout)
        observed.append(result.stdout)
    expected = observed[0].splitlines()
    short = {i: len(body) for i, (_, _, body) in enumerate(records) if len(body) < 2}
    if bounded_length:
        # The legacy reader consumes two bytes even with a zero- or one-byte
        # view. Inputs here have zero padding so its diagnostic value is stable.
        for i, line in enumerate(expected):
            fields = line.split(b" ", 5)
            step = int(fields[1])
            if step not in short:
                continue
            cursor = 3 if fields[0] == b"L" else 4
            assert fields[cursor] == b"2"
            if fields[0] == b"R":
                assert int(fields[3]) == -1094995529  # AVERROR_INVALIDDATA
            fields[cursor] = str(short[step]).encode()
            expected[i] = b" ".join(fields)
    actual = observed[1].splitlines()
    assert len(expected) == len(actual)
    for i, (native, selected) in enumerate(zip(expected, actual)):
        assert native == selected, ("marker trace diverged", i, native[:120], selected[:120])
    returns=[r.split()[:5] for r in observed[0].splitlines() if r.startswith(b"R ")]
    assert len(returns)==len(records)
    return dict(groups=len(groups),markers=len(records),quant=sum(k==1 for k,_,_ in records),
                huffman=sum(k==2 for k,_,_ in records),refused=sum(int(r[3])<0 for r in returns),
                trace_bytes=len(observed[0]),bounded_short_markers=len(short) if bounded_length else 0,
                original_packets={n:len(v) for n,v in inputs.items()})


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("stock","vive","work"):
        p.add_argument("--"+arg, type=Path, required=True)
    p.add_argument("--files", type=Path, nargs="+", required=True)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--bounded-length", action="store_true", help="expect exact short-input cursor consumption")
    a=p.parse_args()
    result=grade(a.stock.resolve(),a.vive.resolve(),a.files,a.work.resolve(),a.sanitize,a.bounded_length)
    (a.work/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result)
