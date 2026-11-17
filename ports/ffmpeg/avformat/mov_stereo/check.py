"""Compare registered QuickTime stereo atoms and their public remuxed video with FFmpeg 8.1.1."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.spherical_mux.check import roundtrips


def atom(tag, payload, declared=None):
    return struct.pack(">I", len(payload) + 8 if declared is None else declared) + tag + payload


@dataclass
class Case:
    op: str
    data: bytes
    declared: int
    flags: int = 0
    max_alloc: int = -1

    def encode(self):
        return struct.pack(">BB2xiQI", ord(self.op), self.flags, self.max_alloc, self.declared & ((1 << 64) - 1),
                           len(self.data)) + self.data


def cases():
    version = b"\xf0\x11\x22\x33"
    for op, data in (("S", version + b"\x00"), ("S", version + b"\x01"), ("S", version + b"\x02"),
                     ("S", version + b"\xff"), ("F", b"\x80\x01\x02\xff")):
        for size in (0, 2, len(data), len(data) + 1, 1 << 63):
            for n in range(len(data) + 1):
                for flags, limit in ((0,-1),(0,0),(1,0),(2,-1)):
                    yield Case(op, data[:n], size, flags, limit)
    stri = lambda val: atom(b"stri", version + bytes([val]))
    hero = lambda val: atom(b"hero", version + bytes([val]))
    cams = atom(b"cams", atom(b"blin", version + bytes.fromhex("8badf00d")))
    comfy = atom(b"cmfy", atom(b"dadj", version + bytes.fromhex("ffffeaee")))
    eyes = lambda boxes: atom(b"eyes", boxes)
    pack = lambda tag: atom(b"pack", atom(b"pkin", version + tag))
    complete = eyes(stri(0x0b) + hero(2) + cams + comfy)
    proj = atom(b"proj", atom(b"prji", version + b"rect"))
    nested = [complete, pack(b"side"), pack(b"over"), pack(bytes(4)), pack(b"bad!"),
              atom(b"pack", atom(b"foo!", b"12345")), atom(b"pack", atom(b"pkin", b"",9)),
              proj + complete + pack(b"over"), pack(b"side") + complete + proj,
              eyes(stri(1) + stri(8) + stri(2) + hero(1) + hero(9)),
              eyes(cams + comfy + hero(2)), eyes(stri(7) + atom(b"what", b"abc") + hero(1)),
              atom(b"xxxx", b"\x00" * 7), complete + atom(b"eyes", b"\x00\x00\x00\x01"),
              eyes(atom(b"cams", atom(b"oops", version + bytes(4)))),
              eyes(atom(b"cmfy", atom(b"oops", version + bytes(4))))]
    nested.extend(eyes(stri(i)) for i in range(16))
    nested.extend(eyes(hero(i) + stri(1)) for i in (0,1,2,3,255))
    nested.extend(eyes(atom(tag, bytes(19), declared)) for tag in (b"stri",b"hero",b"cams",b"cmfy")
                  for declared in (7,9,15,17,23,25,0x80000000))
    nested.extend(eyes(atom(tag, atom(sub, version + bytes(4), n))) for tag,sub in
                  ((b"cams",b"blin"),(b"cmfy",b"dadj")) for n in (0,12,17,0xffffffff))
    for data in nested:
        for n in {0, 3, 7, 8, 12, len(data)//2, len(data) - 1, len(data)}:
            for flags, limit in ((0,-1),(0,0),(1,0),(2,0)):
                yield Case("V", data[:n], len(data), flags, limit)
        for declared in (0,7,len(data)-1,len(data)+1,1 << 63):
            yield Case("V",data,declared)
    for n in range(len(complete) + 1):
        yield Case("V", complete[:n], len(complete))


def callbacks(stock, vive):
    cases_ = list(cases())
    wire = b"".join(c.encode() for c in cases_)
    reads, writes = [], []
    for build in (stock, vive):
        subprocess.run(["make", "-j3", "-f", "Makefile", "-f", HERE / "probe.mk", "mov-stereo-probe"],
                       cwd=build, check=True)
        probe = build / "mov-stereo-probe"
        reads.append(subprocess.check_output([probe], input=wire).split(b"\nEND\n")[:-1])
        writes.append(subprocess.check_output([probe, "write"]).splitlines())
    for case,a,b in zip(cases_, *reads, strict=True):
        if a != b: raise AssertionError(f"{case}\nstock {a!r}\nSurface {b!r}")
    for a,b in zip(*writes, strict=True):
        if a != b: raise AssertionError(f"stock {a!r}\nSurface {b!r}")
    for obj, roots in (("mov", ("mov_stereo_read",)), ("movenc", ("mov_stereo_write_st3d", "mov_stereo_write_fov",
                                                                    "mov_stereo_write_vexu"))):
        symbols = subprocess.check_output(["nm", "-u", vive / f"libavformat/{obj}.o"], text=True)
        if any("vive_" + r not in symbols for r in roots): raise AssertionError(obj)
    return {"reads": dict(Counter(c.op for c in cases_)), "writes": sum(row.startswith(b"write ") for row in writes[0])}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path); p.add_argument("vive", type=Path)
    p.add_argument("--samples", type=Path); p.add_argument("--report", type=Path)
    a = p.parse_args()
    stock,vive = a.stock.resolve(), a.vive.resolve()
    result = {"callbacks": callbacks(stock,vive)}
    if a.samples:
        with TemporaryDirectory() as scratch:
            result["roundtrips"] = roundtrips(stock, vive, a.samples, Path(scratch))
    print(json.dumps(result))
    if a.report: a.report.write_text(json.dumps(result,indent=2) + "\n")
