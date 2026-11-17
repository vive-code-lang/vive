"""Compare VVC decoded-picture hash lifetimes, plane bytes and registered decoder behavior."""
import argparse
import binascii
import ctypes as ct
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
FORMATS = ((8, 1, 0, 0), (8, 3, 1, 1), (10, 3, 1, 0), (12, 3, 0, 0), (16, 1, 0, 0))
INVALIDDATA = -1094995529


def hashes(kind, fmt, width, height):
    depth, planes, sx, sy = FORMATS[fmt]
    fields = bytearray(48)
    for c in range(planes):
        w, h = (width >> sx, height >> sy) if c else (width, height)
        total, data = 0, bytearray()
        for y in range(h):
            for x in range(w):
                val = (x*7103 + y*137 + c*1201 + 97) & ((1 << depth) - 1)
                sample = val.to_bytes(1 if depth == 8 else 2, "little")
                data.extend(sample)
                mask = (x & 255) ^ (y & 255) ^ (x >> 8) ^ (y >> 8)
                total += sum(b ^ mask for b in sample)
        if kind == 0:
            value = hashlib.md5(data).digest()
        elif kind == 1:
            value = binascii.crc_hqx(data, 0x1d0f).to_bytes(2, "big")
        else:
            value = (total & 0xffffffff).to_bytes(4, "little")
        fields[16*c:16*c+len(value)] = value
    return fields


@dataclass
class Event:
    op: str
    kind: int = 0
    fmt: int = 0
    w: int = 4
    h: int = 4
    sign: int = 0
    nulls: int = 0
    limit: int = -1
    field: bytes = bytes(48)
    expected: int | None = None

    def wire(self):
        return f"{self.op} {self.kind} {self.fmt} {self.w} {self.h} {self.sign} {self.nulls} {self.limit} {self.field.hex()}\n"


def corpus():
    events = [Event("F"), Event("F"), Event("I", -1, expected=0), Event("I", 3, expected=-22),
              Event("V", 0, expected=-22), Event("I", 0, nulls=1, expected=-22), Event("F")]
    for limit in (0, 8, 24, 80, 88, 96):
        events.extend((Event("I", limit=limit), Event("I", 0, expected=0),
                       Event("I", 0, limit=0, expected=0), Event("I", 2, limit=0, expected=0),
                       Event("I", 0, limit=0, expected=-12), Event("I", 0, expected=0), Event("F")))
    for kind in range(3):
        events.extend((Event("I", kind, expected=0), Event("V", (kind+1)%3, expected=-22),
                       Event("V", kind, fmt=5, expected=-22)))
        for flag in (1, 2, 4):
            events.append(Event("V", kind, nulls=flag, expected=-22))
        for fmt, (_, n, sx, sy) in enumerate(FORMATS):
            for w,h in ((0,0), (0,7), (5,0), (1,1), (9,7), (65,33), (259,3), (3,257)):
                f = hashes(kind, fmt, w, h)
                for direction in (0, 1, 6, 7):
                    events.append(Event("V", kind, fmt,w,h,direction,field=f,expected=0))
                for c in range(n):
                    bad=f.copy(); bad[c*16] ^= 1
                    events.append(Event("V", kind,fmt,w,h,6,field=bad,expected=INVALIDDATA))
    events.extend((Event("F"),Event("V",2,expected=-22)))
    return events


def direct(stock, vive):
    events=corpus()
    text="".join(e.wire() for e in events).encode()
    rows=[]
    for b in (stock,vive):
        subprocess.run(["make","-f","Makefile","-f",HERE/"probe.mk","h274-hash-probe"],cwd=b,check=True)
        rows.append(subprocess.check_output([b/"h274-hash-probe"],input=text).splitlines())
    for i,(event,old,new) in enumerate(zip(events,*rows,strict=True)):
        if old!=new or (event.expected is not None and int(old.split()[1])!=event.expected):
            raise AssertionError((i,event,old,new))
    return len(events)


def check_endian(link):
    # Exercise sample representation independently of the host machine.
    ptr, size, word = ct.c_void_p, ct.c_size_t, ct.c_uint64
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "planes.so"
        subprocess.run(["cc", "-shared", "-o", target, *[link / f"h274_plane_{n}.o"
                                                        for n in ("md5", "crc", "sum")]], check=True)
        lib = ct.CDLL(str(target))
    md5, crc, checksum = lib.vive_h274_plane_md5, lib.vive_h274_plane_crc, lib.vive_h274_plane_sum
    for fn, views, words in ((md5, 5, 6), (crc, 2, 6), (checksum, 1, 5)):
        fn.restype = ct.c_bool
        fn.argtypes = [ptr, size] * views + [word] * words + [ct.POINTER(word)]
    cases = 0
    for big in (False, True):
        for wide in (0, 1):
            step = 1 << wide
            for w,h in ((1,1), (9,7), (259,3), (3,257)):
                for reversed_rows in (False, True):
                    pitch = (w + 2) * step
                    first = (h - 1)*pitch if reversed_rows else 0
                    stride = -pitch if reversed_rows else pitch
                    physical = bytearray([0xa5]) * (pitch * h)
                    logical, masked = bytearray(), 0
                    for y in range(h):
                        for x in range(w):
                            val = (7103*x + 137*y + 97) & ((1 << (8*step)) - 1)
                            pixel = val.to_bytes(step, "big" if big else "little")
                            i = first + y*stride + x*step
                            physical[i:i+step] = pixel
                            logical += val.to_bytes(step, "little")
                            mask = (x & 255) ^ (y & 255) ^ (x >> 8) ^ (y >> 8)
                            masked += sum(b ^ mask for b in pixel)
                    native = bytes(physical)
                    expected = hashlib.md5(logical).digest()
                    digest = ct.create_string_buffer(16)
                    work = ct.create_string_buffer(88)
                    scratch = ct.create_string_buffer(max(1, w*step))
                    result = word()
                    geometry = (first, stride, w, h, wide)
                    if not md5(native, len(native), expected, 16, work, 88, scratch, len(scratch), digest, 16,
                               *geometry, big, ct.byref(result)) or result.value != 1 or digest.raw != expected:
                        raise AssertionError(("md5", big, geometry))
                    if not crc(native, len(native), scratch, len(scratch), *geometry, big, ct.byref(result)) or result.value != binascii.crc_hqx(logical, 0x1d0f):
                        raise AssertionError(("crc", big, geometry, result.value))
                    if not checksum(native, len(native), *geometry, ct.byref(result)) or result.value != masked & 0xffffffff:
                        raise AssertionError(("checksum", big, geometry, result.value))
                    cases += 3
    return cases


def escapes(data, remove=False):
    result = bytearray()
    zeros = 0
    for b in data:
        if zeros == 2:
            if remove and b == 3:
                zeros = 0
                continue
            if not remove and b < 4:
                result.append(3)
                zeros = 0
        result.append(b)
        zeros = zeros + 1 if b == 0 else 0
    return bytes(result)


def frame_digests(stock, data):
    probe = subprocess.check_output([stock/"ffprobe", "-v", "error", "-f", "vvc",
                                     "-show_entries", "stream=width,height,pix_fmt", "-of", "json", "pipe:0"], input=data)
    stream = json.loads(probe)["streams"][0]
    fmt = stream["pix_fmt"].replace("be", "le")
    name = re.fullmatch(r"yuv(420|422|444)p(?:(9|10|12|14|16)le)?", fmt)
    sx,sy = {"420":(1,1), "422":(1,0), "444":(0,0)}[name[1]]
    step = 2 if name[2] else 1
    widths = [stream["width"], stream["width"] >> sx, stream["width"] >> sx]
    heights = [stream["height"], stream["height"] >> sy, stream["height"] >> sy]
    raw = subprocess.check_output([stock/"ffmpeg", "-v", "error", "-threads", "1", "-f", "vvc",
                                  "-i", "pipe:0", "-c:v", "rawvideo", "-pix_fmt", fmt,
                                  "-fps_mode", "passthrough", "-f", "rawvideo", "pipe:1"], input=data)
    known = {}
    pos=0
    while pos < len(raw):
        md5,crc,checksum = bytearray(),bytearray(),bytearray()
        for w,h in zip(widths, heights, strict=True):
            plane = raw[pos:pos+w*h*step]; pos += len(plane)
            md5.extend(hashlib.md5(plane).digest())
            crc.extend(binascii.crc_hqx(plane, 0x1d0f).to_bytes(2, "big"))
            total=0
            for y in range(h):
                for x in range(w):
                    mask = (x & 255) ^ (y & 255) ^ (x >> 8) ^ (y >> 8)
                    at = (y*w+x)*step
                    total += sum(b ^ mask for b in plane[at:at+step])
            checksum.extend((total & 0xffffffff).to_bytes(4, "big"))
        known[bytes(md5)] = (bytes(md5), bytes(crc), bytes(checksum))
    return known


def rewritten(data, digests, kind, corrupt):
    matches = list(re.finditer(b"\x00\x00(?:\x00)?\x01", data))
    out = bytearray(data[:matches[0].start()])
    seen=0
    for i,m in enumerate(matches):
        body = data[m.end():matches[i+1].start() if i+1 < len(matches) else len(data)]
        if len(body) >= 2 and body[1] >> 3 == 24:  # suffix SEI NAL
            rbsp=escapes(body[2:], remove=True)
            # PHSH_B_1 carries one decoded-picture-hash message per picture.
            if rbsp[:4] == bytes((132,50,0,0)):
                digest = bytearray(digests[rbsp[4:52]][kind])
                if corrupt and seen==1: digest[-1] ^= 1
                rbsp = bytes((132,len(digest)+2,kind,0)) + digest + rbsp[52:]
                body = body[:2] + escapes(rbsp)
                seen += 1
        out += data[m.start():m.end()] + body
    if seen < 2: raise AssertionError("expected multiple decoded-picture MD5s in the VVC fixture")
    return bytes(out),seen


def decode(stock, vive, sample):
    data=sample.read_bytes()
    known=frame_digests(stock,data)
    result={}
    for name,kind in (("md5",0),("crc16",1),("checksum",2)):
        for corrupt in (False,True):
            wire,pictures=rewritten(data,known,kind,corrupt)
            observations=[]
            for build in (stock,vive):
                cmd=[build/"ffmpeg","-nostdin","-v","debug","-xerror","-threads","1","-err_detect",
                     "crccheck+explode","-f","vvc","-i","pipe:0","-c:v","rawvideo","-bitexact",
                     "-fps_mode","passthrough","-f","framecrc","pipe:1"]
                p=subprocess.run(cmd,input=wire,capture_output=True)
                checks=re.findall(br"Verifying checksum for frame with decode_order (\d+): (correct|incorrect)",p.stderr)
                observations.append((p.returncode,p.stdout,checks))
            old,new=observations
            bad=any(v==b"incorrect" for _,v in old[2])
            if old!=new or not old[2] or bool(old[0])!=corrupt or bad!=corrupt:
                raise AssertionError((name,corrupt,old[0],new[0],old[2],new[2]))
            if not corrupt and len(set(n for n,v in old[2] if v==b"correct"))!=pictures:
                raise AssertionError((name,"decoder skipped picture verification"))
            result[name+("/corrupt" if corrupt else "/valid")] = {"exit":old[0],"checks":len(old[2])}
    return result


if __name__ == "__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("stock",type=Path)
    a.add_argument("vive",type=Path)
    a.add_argument("--vvc",type=Path,help="PHSH_B_1.bit from the VVC FATE conformance suite")
    a.add_argument("--report",type=Path)
    args=a.parse_args()
    result={"direct_events":direct(args.stock.resolve(),args.vive.resolve())}
    result["plane_endian_comparisons"] = check_endian(args.vive.resolve().parent/"link")
    if args.vvc: result["registered_vvc"]=decode(args.stock.resolve(),args.vive.resolve(),args.vvc)
    if args.report: args.report.write_text(json.dumps(result,indent=2)+"\n")
    print(result)
