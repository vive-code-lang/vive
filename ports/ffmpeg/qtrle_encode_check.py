"""Compare checked QTRLE encoding with stock packet bytes, decoded frames and AVFrame custody."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from qtrle_check import PIN, PTR, REPO, SIZE, UP, WORD, link_line

FORMATS = {"gray": (40, 4), "rgb555be": (16, 2), "rgb24": (24, 3), "argb": (32, 4)}
CACHE = REPO/".research-cache/ffmpeg"


def frames(fmt, groups, height, seed):
    depth, unit = FORMATS[fmt]
    width = groups * 4 if depth == 40 else groups
    rng = random.Random(seed)
    raster = [[rng.randbytes(unit) for _ in range(groups)] for _ in range(height)]
    middle = height // 2
    if groups >= 128:
        raster[0][:128] = [b'\x9e'*unit] * 128
    def snap():
        return b"".join(pixel for line in raster for pixel in line)
    result = [snap(), snap()]
    raster[middle][-1] = b'\xe0'*unit
    result.append(snap())
    raster[0][0], raster[-1][-1] = b'\x00'*unit, b'\xff'*unit
    result.append(snap())
    raster[middle] = [bytes([(x//3)%9])*unit for x in range(groups)]
    result += [snap(), snap()]
    for y in range(height):
        raster[y] = [rng.randbytes(unit) if x%7 < 3 else bytes([17*y+1])*unit for x in range(groups)]
    result.append(snap())
    raster[middle][groups//2:] = [b'\x75'*unit] * (groups - groups//2)
    result.append(snap())
    result.append(snap())
    raster[middle][0] = b'\x01'*unit
    result.append(snap())
    return width, result


def native_bytes(fmt, frames):
    if fmt == "gray":
        # The MOV demuxer supplies the fixed QuickTime gray palette. Entry zero is white.
        pal = b"".join((0xff000000 | ((255-i)*0x010101)).to_bytes(4, sys.byteorder) for i in range(256))
        return "pal8", b"".join(bytes(v^255 for v in frame) + pal for frame in frames)
    if fmt == "rgb555be":
        def native(data):
            return b"".join(int.from_bytes(data[i:i+2], "big").to_bytes(2, sys.byteorder)
                            for i in range(0, len(data), 2))
        return ("rgb555be" if sys.byteorder == "big" else "rgb555le"), b"".join(map(native, frames))
    return fmt, b"".join(frames)


def inspect_packet(packet, unit, height):
    assert len(packet) == int.from_bytes(packet[:4], "big")
    if len(packet) == 7:
        assert packet[4:] == bytes(3)
        return "duplicate", set(), set(), set()
    flag = int.from_bytes(packet[4:6], "big")
    n = height if not flag else int.from_bytes(packet[10:12], "big")
    assert flag in (0, 8)
    pos = 14 if flag else 6
    skipped, repeated, literal = set(), set(), set()
    for _ in range(n):
        assert packet[pos]
        skipped.add(packet[pos]-1)
        pos += 1
        while packet[pos] != 255:
            op = packet[pos]
            pos += 1
            if op == 0:
                skipped.add(packet[pos]-1)
                pos += 1
            elif op > 127:
                repeated.add(256-op)
                pos += unit
            else:
                literal.add(op)
                pos += op*unit
        pos += 1
    assert packet[pos:] == bytes(1)
    return "partial" if flag else "whole", skipped, repeated, literal


def encode(build, raw, out, fmt, w, h, gop):
    subprocess.run([build/"ffmpeg", "-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", fmt,
                    "-s", f"{w}x{h}", "-r", "11", "-i", raw, "-c:v", "qtrle", "-pix_fmt", fmt,
                    "-g", str(gop), "-threads", "1", out], check=True)
    probe = json.loads(subprocess.check_output([build/"ffprobe", "-v", "error", "-show_entries",
            "packet=pos,size,pts,dts,duration,flags:stream=codec_name,pix_fmt,width,height", "-of", "json", out]))
    assert probe["streams"][0]["codec_name"] == "qtrle"
    data = out.read_bytes()
    packets = [data[int(p.pop("pos")):][:int(p["size"])] for p in probe["packets"]]
    return packets, probe["packets"]


def api_client(build, tmp, mode):
    config = dict(s.split("=",1) for s in (build/"ffbuild/config.mak").read_text().splitlines()
                  if "=" in s and not s.startswith("#"))
    exe = tmp/(mode+"-api")
    flags = [os.environ.get("CC","cc"), "-O2", "-std=c11", "-I", build, "-I", build/"src",
             UP/"qtrle_encode_api.c", build/"libavcodec/libavcodec.a", build/"libavutil/libavutil.a"]
    if mode == "vive":
        flags += ["-L"+str(build.parent/"link")]
    for name in ("avcodec","avutil"):
        flags += shlex.split(config["EXTRALIBS-"+name])
    subprocess.run([*flags,"-o",exe],check=True)
    return exe


def api(exe, directory, fmt, w, h, gop, flip, raw, packets):
    directory.mkdir()
    p = subprocess.run([exe,fmt,str(w),str(h),str(gop),str(flip),raw,directory],capture_output=True)
    assert p.returncode == 0, (fmt, flip, p.stdout, p.stderr, p.returncode)
    lines = p.stdout.decode().splitlines()
    assert lines[0] == "open 0" and len(lines) == len(packets)+1
    refs = []
    for i, (line, packet) in enumerate(zip(lines[1:], packets)):
        name, ordinal, pts, key, size, ref, reused = line.split()
        assert (name, int(ordinal), int(pts), int(key), int(size)) == (
            "packet", i, 3*i+2, int(gop == 0 or i % abs(gop) == 0), len(packet))
        assert (directory/f"{i}.qtrle").read_bytes() == packet
        assert int(reused) == int(i==1)
        refs.append(int(ref))
    assert min(refs) >= 2, refs
    return refs


class Direct:
    def __init__(self, vive, tmp):
        so, link = tmp/"encoder.so", vive.parent/"link"
        subprocess.run([os.environ.get("CC","cc"), "-O2", "-std=c11", "-fPIC", "-shared", "-I", REPO/"core/runtime",
                        link/"qtrle_encode.c", link/"qtrle_encode_sizes.c", "-o", so], check=True)
        lib = ct.CDLL(str(so))
        self.sizes, self.encode = lib.vive_qtrle_encode_sizes, lib.vive_qtrle_encode
        self.sizes.argtypes = [WORD]*3 + [ct.POINTER(WORD)]*2
        self.encode.argtypes = [PTR,SIZE]*4 + [WORD]*9 + [ct.POINTER(WORD)]*2
        self.sizes.restype = self.encode.restype = ct.c_bool

    def run(self, fmt, w, h, gop, frames, packets):
        depth, unit = FORMATS[fmt]
        row = len(frames[0])//h
        nwork, cap = WORD(), WORD()
        assert self.sizes(w,h,depth,ct.byref(nwork),ct.byref(cap))
        work = ct.create_string_buffer(nwork.value)
        dst = ct.create_string_buffer(cap.value + 16)
        def plane(frame, index):
            pitch, flip = row+3+index%3, index&1
            rows = [frame[i:i+row] for i in range(0,len(frame),row)]
            if flip:
                rows.reverse()
            return (b'\xa5'*(pitch-row)).join(rows), pitch, flip
        for i, (frame, pkt) in enumerate(zip(frames,packets)):
            src, pitch, flip = plane(frame, i)
            prv, op, of = plane(frames[i-1], i-1) if i else (b'',0,0)
            args = (w,h,pitch,flip,op,of,depth,i,abs(gop))
            for bad in ([None,"scratch","destination","current","previous"] if i==2 else [None]):
                ct.memset(dst,0xe3,len(dst)); size,key = WORD(991),WORD(992)
                sl,pl = len(src)-(bad=="current"),len(prv)-(bad=="previous")
                ok = self.encode(src,sl,prv,pl,work,len(work)-(bad=="scratch"),ct.addressof(dst)+8,
                                 cap.value-(bad=="destination"),*args,ct.byref(size),ct.byref(key))
                reads_previous = i and gop and i % abs(gop)
                if bad and (bad != "previous" or reads_previous):
                    assert not ok and (size.value,key.value)==(991,992) and dst.raw==b'\xe3'*len(dst), (fmt,bad)
                else:
                    assert ok and (size.value,key.value)==(len(pkt),int(gop==0 or i%abs(gop)==0))
                    assert dst.raw == b'\xe3'*8 + pkt + b'\xe3'*(len(dst)-len(pkt)-8), (fmt,w,i)
        return len(packets)+4


def sample(stock, vive, tmp, clients, plain, fmt, groups, h, gop, seed):
    w, pictures = frames(fmt,groups,h,seed)
    raw = tmp/"source.raw"
    raw.write_bytes(b"".join(pictures))
    arms = {"stock":stock, "vive":vive}
    outputs = {name:tmp/(name+".mov") for name in arms}
    encoded = {name:encode(build,raw,outputs[name],fmt,w,h,gop) for name,build in arms.items()}
    assert encoded["stock"] == encoded["vive"], (fmt,w,h,gop)
    packets, metadata = encoded["stock"]
    pf, expected = native_bytes(fmt,pictures)
    for file in outputs.values():
        for build in arms.values():
            data = subprocess.check_output([build/"ffmpeg","-v","error","-xerror","-threads","1","-i",file,
                "-map","0:v:0","-fps_mode","passthrough","-pix_fmt",pf,"-f","rawvideo","pipe:1"])
            assert data == expected, (fmt,w,h,file,build)
    held = {}
    for mode,client in clients.items():
        for flip in (0,1):
            label = f"{mode}-{flip}"
            held[label] = api(client,tmp/f"{fmt}-{groups}-{gop}-{label}",fmt,w,h,gop,flip,raw,packets)
    direct_count = plain.run(fmt,w,h,gop,pictures,packets)
    kinds = [inspect_packet(p, FORMATS[fmt][1], h) for p in packets]
    for i, p in enumerate(metadata):
        assert ("K" in p["flags"]) == (gop == 0 or i%abs(gop)==0), (fmt,i,p)
    return {"format":fmt,"width":w,"height":h,"gop":gop,"frames":len(packets),"packet_bytes":sum(map(len,packets)),
            "packet_sizes":list(map(len,packets)),"key_flags":[p["flags"] for p in metadata],
            "packet_kinds":[row[0] for row in kinds],"longest_skip_repeat_literal":
            [max({0}.union(*(x[i] for x in kinds))) for i in (1,2,3)],"native_bytes_per_decode":len(expected),
            "reader_pairs":len(arms)**2,"direct_checks":direct_count,"held_refs":held,
            "same_avframe_resent_at_ordinal":1}


def dispatch(stock, vive, tmp):
    imports = {}
    for build, mode in ((stock, "stock"), (vive, "vive")):
        output = subprocess.check_output(["nm", "-u", build/"libavcodec/qtrleenc.o"], text=True)
        syms = sorted(s for line in output.splitlines() if line.split()
                      and (s := line.split()[-1].lstrip("_")).startswith("vive_qtrle_"))
        assert syms == ([] if mode == "stock" else ["vive_qtrle_encode", "vive_qtrle_encode_sizes",
            "vive_qtrle_history_close", "vive_qtrle_history_new", "vive_qtrle_history_update"])
        imports[mode] = syms
    src, obj, exe = tmp/"refuse.c", tmp/"refuse.o", tmp/"ffmpeg-refuse"
    src.write_text('''#include <stdio.h>
#include "qtrle_encode_vive.h"
bool vive_qtrle_encode(const uint8_t *s,size_t ns,const uint8_t *p,size_t np,uint8_t *w,size_t nw,
                       uint8_t *d,size_t nd,uint64_t width,uint64_t height,uint64_t pitch,uint64_t flip,
                       uint64_t op,uint64_t of,uint64_t depth,uint64_t ord,uint64_t gop,
                       uint64_t *size,uint64_t *key) {
    fprintf(stderr,"QTRLE refuse %u\\n",(unsigned)depth); return false;
}
''')
    link = link_line(vive)
    subprocess.run([link[0], "-std=c11", "-I", UP, "-c", src, "-o", obj], check=True)
    link[link.index("ffmpeg_g")] = str(exe)
    link.insert(link.index("-lvive_qtrle"), str(obj))
    subprocess.run(link, cwd=vive, check=True)
    refused = {}
    for fmt, (depth, _) in FORMATS.items():
        width, pictures = frames(fmt, 5, 3, 182)
        p = subprocess.run([exe,"-v","error","-xerror","-f","rawvideo","-pix_fmt",fmt,"-s",f"{width}x3",
            "-i","pipe:0","-c:v","qtrle","-pix_fmt",fmt,"-f","framecrc","pipe:1"], input=pictures[0], capture_output=True)
        assert p.returncode and f"QTRLE refuse {depth}".encode() in p.stderr
        assert not any(row.startswith(b"0,") for row in p.stdout.splitlines()), fmt
        refused[fmt] = p.returncode
    return {"imports":imports, "refusing_encoder_exit":refused}


def sanitize(vive,tmp):
    executable=tmp/"encode-guard"
    subprocess.run([os.environ.get("CC","clang"), "-O1", "-g", "-std=c11", "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all", "-I", UP, "-I", REPO/"core/runtime", UP/"qtrle_encode_guard.c",
        vive.parent/"link/qtrle_encode.c", vive.parent/"link/qtrle_encode_sizes.c", "-o", executable], check=True)
    subprocess.run([executable],check=True)
    return 4*10*5


def fate(stock, vive):
    result = {}
    for mode, build in (("stock",stock), ("vive",vive)):
        subprocess.run(["make","KEEP_FILES=1","fate-vsynth1-qtrle"], cwd=build, check=True)
        receipt = (build/"tests/data/fate/vsynth1-qtrle.rep").read_text().strip()
        assert receipt.startswith("vsynth1-qtrle:0:"), receipt
        result[mode] = receipt
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock",type=Path,default=CACHE/"qtrle-encode-managed/stock")
    p.add_argument("--vive",type=Path,default=CACHE/"qtrle-encode-managed/vive")
    p.add_argument("--report",type=Path)
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--fate",action="store_true")
    args=p.parse_args()
    stock,vive = args.stock.resolve(),args.vive.resolve()
    with tempfile.TemporaryDirectory() as name:
        tmp=Path(name)
        clients = {mode:api_client(build,tmp,mode) for mode,build in (("stock",stock),("vive",vive))}
        direct = Direct(vive,tmp)
        rows = [sample(stock,vive,tmp,clients,direct,fmt,groups,h,gop,2000+groups) for fmt in FORMATS
                for groups,h,gop in [(1,1,0),(11,5,5),(521,5,17),(129,3,3),(255,3,-3)]]
        for fmt in FORMATS:
            wide = next(r for r in rows if r["format"] == fmt and r["width"]==(2084 if fmt=="gray" else 521))
            assert wide["longest_skip_repeat_literal"] == [254,128,127], wide
            assert set(wide["packet_kinds"]) == {"whole","partial","duplicate"}
        refusal = {}
        for mode,client in clients.items():
            refusal[mode] = {}
            for fmt,width in (("pal8",16),("gray",7),("rgba",15)):
                q=subprocess.run([client,fmt,str(width),"1","5","0",tmp/"unused",tmp],capture_output=True)
                assert q.returncode==1 and q.stdout.startswith(b"open -"), (fmt,q.stdout,q.stderr)
                refusal[mode][f"{fmt}-{width}"]=int(q.stdout.split()[1])
        report={"ffmpeg":PIN,"profiles":rows,"unsupported":refusal,"dispatch":dispatch(stock,vive,tmp)}
        if args.sanitize:
            report["asan_ubsan_exact_span_calls"]=sanitize(vive,tmp)
        if args.fate:
            report["fate"]=fate(stock,vive)
    data=json.dumps(report,indent=2)+"\n"
    if args.report:
        args.report.write_text(data)
    else:
        print(data,end="")


if __name__=="__main__":
    main()
