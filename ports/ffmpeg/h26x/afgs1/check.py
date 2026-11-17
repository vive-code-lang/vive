"""Compare AFGS1 parameter sets, frame ownership and grain application with stock FFmpeg."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import struct
import subprocess


HERE = Path(__file__).resolve().parent


def u(value, width):
    return format(value, f"0{width}b")


def octets(bits):
    return bytes(int(bits[i:i+8].ljust(8, "0"), 2) for i in range(0, len(bits), 8))


def explicit_points(count, chroma, overflow):
    wire = u(count, 4)
    if count or chroma:
        wire += u(7, 3) + u(3, 2)  # eight-bit increments and scales
        if chroma:
            wire += u(230, 8)
        for i in range(count):
            wire += u((200 if overflow else 3 + i), 8) + u((67 + 49*i) % 256, 8)
    return wire


def predicted_points(resolution, count, plane):
    scale, offset = ((191, -94), (-132, 239), (0, 17))[plane]
    wire = u(scale+256, 9) + u(offset+256, 9) + u(resolution, 3)
    if resolution:
        wire += "".join(u((3*i+plane) % (1 << resolution), resolution) for i in range(count)) + u(7, 3)
    return wire


def grain_set(slot, *, dimensions=(37, 35), shape=(1, 1), scale_from_y=False,
              prediction=None, counts=(3, 2, 2), signal=None, seed=38173,
              lag=1, overflow=False, overlap=True, clip=False, declared=None):
    """A full set or a prediction from the first set's three, two and two points."""
    wire = u(slot, 3) + "1" + u(seed, 16) + "1"
    wire += "0000" + u(dimensions[0], 12) + u(dimensions[1], 12)
    wire += "1" if shape is None else "0" + u(shape[0], 1) + u(shape[1], 1)
    if signal is None:
        wire += "0"
    else:
        depth, *color = signal
        wire += "1" + u(depth - 8, 3)
        wire += "1" + "".join(u(val, w) for val, w in zip(color, (8, 8, 8, 1))) if color else "0"
    wire += u(int(prediction is not None), 1)
    actual = list(counts)
    for plane in range(1 if shape is None else 3):
        if plane == 1:
            wire += u(int(scale_from_y), 1)
            if scale_from_y:
                break
        pred = None if prediction is None else prediction[plane]
        if prediction is not None:
            wire += u(int(pred is not None), 1)
        if pred is None:
            wire += explicit_points(counts[plane], plane > 0, overflow)
        else:
            actual[plane] = (3, 2, 2)[plane] if pred else 0
            wire += predicted_points(pred, actual[plane], plane)
    if shape is None or scale_from_y:
        actual[1:] = (0, 0)
    wire += "01" + u(lag, 2)
    for plane in range(3):
        if actual[plane] or (plane and scale_from_y):
            n = 2*lag*(lag+1) + bool(plane and actual[0])
            wire += "01" + "".join(u((13*i + plane*5) % 64, 6) for i in range(n))
    wire += "10" + "01"
    for plane in (1, 2):
        if actual[plane] and (prediction is None or prediction[plane] is None):
            wire += u(23*plane, 8) + u(150+plane, 8) + u(294+plane, 9)
    wire += u(int(overlap), 1) + u(int(clip), 1)
    length = (len(wire) + 9 + 7)//8
    return ("0" + u(length if declared is None else declared, 8) + wire).ljust(8*length, "0")


def packet(*sets):
    return octets("10000" + u(len(sets)-1, 3) + "".join(sets))


@dataclass(frozen=True)
class Event:
    name: str
    op: str
    data: bytes = b""
    limit: int = -1
    format: int = 0
    slot: int = 0

    def wire(self):
        return struct.pack(">BBBBiI", ord(self.op), self.format, self.slot, 0, self.limit,
                           len(self.data)) + self.data


def corpus():
    base = grain_set(0)
    good = packet(base, grain_set(3, prediction=(3, None, 2)), grain_set(7, prediction=(0, 0, 0)))
    e = [Event("three sets", "P", good), Event("attach", "A"),
         Event("duplicate frame attachments", "A"), Event("invalid size retains prior sets", "N"),
         Event("disable retains prior sets", "P", b"\x00"), Event("disabled attachment", "A"),
         Event("reset sets while frame retains old buffers", "U"), Event("release frame refs", "F")]
    for i, s in enumerate((grain_set(1, shape=None, signal=(12,)), grain_set(2, shape=(0, 1), lag=3),
                           grain_set(3, scale_from_y=True, signal=(10, 9, 16, 9, 1)),
                           grain_set(4, counts=(14,10,10)), grain_set(5, counts=(0,0,0)),
                           grain_set(6, shape=(0,0), counts=(0,2,0), lag=2))):
        e += [Event(f"shape/{i}", "P", packet(s)), Event("attach shape", "A"), Event("release shape", "F")]
    # A non-applied or non-updated set advances only through its abbreviated syntax.
    none = "1" + "00" + u(6,3) + "0"
    same = "0" + u(4,8) + u(6,3) + "1" + u(202,16) + "0"
    for label, wire in (("non-applying precedes explicit", packet(none,base)),
                         ("non-updating precedes explicit", packet(same,base)),
                         ("unavailable first reference",packet(none,grain_set(2,prediction=(1,1,1)))),
                         ("prediction before reference",packet(grain_set(1,prediction=(3,0,None)))),
                         ("duplicate set",packet(base,base)),("short declaration",packet(grain_set(2,declared=2))),
                         ("invalid luma count",packet(grain_set(1,counts=(15,2,1)))),
                         ("invalid chroma count",packet(grain_set(1,counts=(0,11,0)))),
                         ("point cumulative overflow",packet(grain_set(1,overflow=True))),
                         ("reserved primaries",packet(grain_set(1,signal=(8,0,1,1,1)))),
                         ("reserved transfer",packet(grain_set(1,signal=(8,1,3,1,0)))),
                         ("reserved matrix",packet(grain_set(1,signal=(8,1,1,3,0))))):
        e += [Event("restore", "P", good), Event(label, "P", wire), Event("post-parse attach", "A"),
              Event("clear frame", "F")]
    for resolution in (0,1,3,7):
        for predictions in ((resolution,None,7),(None,resolution,0),(0,0,resolution),(resolution,resolution,resolution)):
            e.append(Event("component prediction", "P", packet(base,grain_set(1,prediction=predictions))))
    for n in range(len(good)+1):
        e.append(Event(f"truncated/{n}", "P", good[:n]))
    rng = random.Random(0xAF651)
    for i in range(100):
        data=bytearray(good)
        for _ in range(1+i%4):
            at=rng.randrange(len(data));data[at] ^= 1 << rng.randrange(8)
        e.append(Event(f"mutated/{i}", "P", bytes(data)))
    for limit in (0, 8, 31, 64, 128, 4096):
        e += [Event("restore for refused parse","P",good), Event("allocation during parse","P",good,limit),
              Event("restore for refused attachment","P",good), Event("allocation during attachment","A",limit=limit),
              Event("retry attachment","A"), Event("drop attached references","F")]
    for profile, begin, end in ((grain_set(0,shape=None),0,4),(base,4,20)):
        e.append(Event("prepare synthesizer", "P", packet(profile)))
        e += [Event(f"draw/{i}", "G", format=i) for i in range(begin,end)]
    for profile in (grain_set(0,scale_from_y=True),grain_set(0,counts=(0,0,0)),
                    grain_set(0,counts=(0,0,2),clip=True),grain_set(0,overlap=False,lag=3)):
        e += [Event("prepare sample selection","P",packet(profile)),Event("sample selection","G",format=4)]
    return e


def probe(build):
    subprocess.run(["make","-f","Makefile","-f",HERE/"probe.mk","afgs1-probe"],cwd=build,check=True)
    return build/"afgs1-probe"


def direct(stock,candidate):
    cases=corpus()
    wire=b"".join(e.wire() for e in cases)
    controls=[subprocess.check_output([probe(build)],input=wire).splitlines() for build in (stock,candidate)]
    status=Counter()
    for event,expected,observed in zip(cases,*controls,strict=True):
        if expected!=observed:
            off=next((i for i,(x,y) in enumerate(zip(expected,observed)) if x!=y),min(len(expected),len(observed)))
            raise AssertionError(f"{event.name}/{event.op}: difference at {off}: "
                                 f"stock={expected[off:off+50]!r} candidate={observed[off:off+50]!r}")
        code=int(re.search(rb"ret:(-?\d+)",expected)[1])
        status[event.op,code]+=1
        if event.name=="three sets" and b"enabled:1 mask:89" not in expected:
            raise AssertionError("the prediction fixture did not publish three sets")
        if event.name=="draw/4" and b"changed:1 ret:0" not in expected:
            raise AssertionError("the color synthesis fixture did not modify pixels")
    return {f"{op}/{code}":n for (op,code),n in sorted(status.items())}


def sei_nal(data, codec):
    # The pinned T.35 AOM handler checks two remaining bytes, then reads an
    # eight-bit provider-oriented code. Its accepted on-wire value is 0x01.
    t35=bytes.fromhex("b5589001")+data
    raw=b"\x04"+b"\xff"*(len(t35)//255)+bytes([len(t35)%255])+t35+b"\x80"
    out=bytearray(b"\0\0\1" + (b"\x4e\x01" if codec == "hevc" else b"\0\xb9"))
    zero=0
    for b in raw:
        if zero==2 and b<=3:
            out.append(3);zero=0
        out.append(b)
        zero=zero+1 if b==0 else 0
    return bytes(out)


def decode(stock, candidate, sample, codec):
    raw = sample.read_bytes()
    nals = re.finditer(b"\x00\x00(?:\x00)?\x01(..)", raw, re.DOTALL)
    if codec == "hevc":
        first = next(m for m in nals if ((m[1][0] >> 1) & 63) < 32)
    else:
        first = next(m for m in nals if m[1][1] >> 3 < 12)

    def run(build, tool, args, data):
        return subprocess.check_output([build / tool, "-v", "error", "-threads", "1", *args], input=data)

    args = ["-f", codec, "-show_entries", "stream=width,height", "-of", "json", "pipe:0"]
    size = json.loads(run(stock, "ffprobe", args, raw))["streams"][0]
    # An unspecified colour description matches the real decoder output.
    msg = sei_nal(packet(grain_set(0, dimensions=(size["width"], size["height"]))), codec)
    mixed = raw[:first.start()] + msg + raw[first.start():]
    show = ["-export_side_data", "+film_grain", "-f", codec, "-show_frames", "-of", "json", "pipe:0"]
    metadata = [run(build, "ffprobe", show, mixed) for build in (stock, candidate)]
    # FFmpeg 8.1.1 admits AOM registered user data only for HEVC.
    if metadata[0] != metadata[1] or (b"Film grain parameters" in metadata[0]) != (codec == "hevc"):
        raise AssertionError(f"{sample.name}: mismatched AFGS1 side data")
    args = ["-f", codec, "-i", "pipe:0", "-map", "0:v:0", "-c:v", "rawvideo",
            "-bitexact", "-f", "framecrc", "pipe:1"]
    native = [run(build, "ffmpeg", args, mixed) for build in (stock, candidate)]
    if native[0] != native[1]:
        raise AssertionError(f"{sample.name}: decoded frame bytes differ")
    if codec == "hevc":
        if native[0] == run(stock, "ffmpeg", ["-export_side_data", "+film_grain", *args], mixed):
            raise AssertionError(f"{sample.name}: the injected parameters did not change the decoded pixels")
    elif native[0] != run(stock, "ffmpeg", args, raw):
        raise AssertionError(f"{sample.name}: VVC consumed the HEVC-only parameters")
    frames = sum(row.startswith(b"0,") for row in native[0].splitlines())
    if not frames:
        raise AssertionError(f"{sample.name}: no decoded frames")
    return frames


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock",type=Path)
    p.add_argument("candidate",type=Path)
    p.add_argument("samples",nargs="*",type=Path,help="raw HEVC FATE elementary streams")
    p.add_argument("--vvc-sample", action="append", type=Path, default=[], help="raw VVC elementary stream")
    p.add_argument("--report",type=Path)
    a=p.parse_args()
    stock,candidate=a.stock.resolve(),a.candidate.resolve()
    samples = [(s, "hevc") for s in a.samples] + [(s, "vvc") for s in a.vvc_sample]
    result = {"direct": direct(stock, candidate),
              "decoded_frames": {s.name: decode(stock, candidate, s, codec) for s, codec in samples}}
    if a.report: a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__=="__main__":
    main()
