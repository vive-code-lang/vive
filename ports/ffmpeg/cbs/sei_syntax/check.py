"""Compare shared H.26x SEI fields, message framing, typed ownership and real stream edits."""
import argparse
import os
import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.sei_syntax.build import ROOTS
from qoi_upstream_check import link_line


def probe(build, tmp, name, cc):
    obj, exe = tmp / (name + ".o"), tmp / name
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    cmd = [a for a in link_line(build) if not a.endswith(".o")]
    cmd.insert(1, obj)
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def ub(n, value):
    return f"{value:0{n}b}"


def ue(value):
    word = f"{value+1:b}"
    return "0" * (len(word)-1) + word


def se(value):
    return ue(2*abs(value) - (value > 0))


def payload(bits):
    if len(bits) % 8:
        bits += "1"
        bits = bits.ljust((len(bits)+7)//8*8, "0")
    return int(bits, 2).to_bytes(len(bits)//8, "big")


def number(value):
    groups, tail = divmod(value, 255)
    return b"\xff"*groups + bytes([tail])


def tape():
    grain = "0" + ub(2,1) + "1" + ub(3,2) + ub(3,1) + "1" + ub(8,1) + ub(8,17) + ub(8,9)
    grain += ub(2,1) + ub(4,3) + "101"
    grain += ub(8,1) + ub(3,1) + ub(8,0) + ub(8,127) + se(-3) + se(7)
    grain += ub(8,128) + ub(8,255) + se(-256) + se(96)
    grain += ub(8,0) + ub(3,0) + ub(8,20) + ub(8,150) + se(-9) + "1"
    packing = ue(2) + "0" + ub(7,3) + "0" + ub(6,2) + "101001" + ub(16,0x4567) + ub(8,0) + "10"
    fixtures = [
        (3, b"\xff"*6), (3,b"\xff\xff\x80"), (4,b"\xb5\x15\x29"), (4,b"\xff\x12\x37\x68"),
        (5,bytes(range(24))), (19,payload(grain)), (19,payload("1")),
        (45,payload(packing)), (45,payload(ue(8)+"10")),
        (47,payload("01"+ub(3,5)+"101")), (168,payload("1111"+"01"+"0")),
        (168,payload("011"+ub(8,3)+"10"+"1")),
        (132,b"\x00\x00"+bytes(range(48))), (132,b"\x01\x80\xa5\x11"),
        (132,b"\x02\x00"+bytes(range(12))), (137,bytes(range(24))),
        (144,bytes.fromhex("00 80 01 00")), (144,bytes.fromhex("00 80 01 00 b4 60")),
        (144,bytes.fromhex("00 80 01 00 00")), (147,b"\x10"),
        (148,struct.pack(">IHH",131071,30000,43500)), (148,struct.pack(">IHH",131071,60000,43500)),
        (510,bytes(range(255))+bytes(range(12))),
    ]
    rows = []
    def add(codec, mode, t, bits, cap, declared, data):
        rows.append(struct.pack(">BBIHHHH",codec,mode,t,bits,cap,declared,len(data))+data)
    for t, data in fixtures:
        for codec in ((0,1,2) if t in (3,4,5,137,144,147,148,510) else (2,)):
            w = len(data)*8
            cut = range(w+1) if w <= 160 else [0,1,7,8,17,32,w//2,w-1,w]
            for bits in cut:
                add(codec,0,t,bits,len(data)+16,len(data),data)
            for cap in sorted(set([0,1,2,max(len(data)-1,0),len(data),len(data)+16])):
                add(codec,0,t,w,cap,len(data),data)
            add(codec,2,t,w,len(data)+16,len(data),data)
            if t in (3,4,5,510):
                add(codec,4,t,w,len(data)+16,len(data),data)
            if t in (4,5):
                for declared in (0,1,2,15):
                    add(codec,0,t,w,len(data)+16,declared,data)
    long = [(510, bytes(range(255))+bytes(range(12))), (144,b"\x00\x80\x01\x00\x88"), (147,b"\x10")]
    lists = [long, [(4,b"\xff\x11\x22"), (5,bytes(range(20)))], [fixtures[5],fixtures[8]]]
    for i, items in enumerate(lists):
        data = b"".join(number(t)+number(len(d))+d for t,d in items) + b"\x80"
        for codec in ((0,1,2) if i < 2 else (2,)):
            for cut in [0,1,7,8,15,16,24,32,len(data)*4,len(data)*8-1,len(data)*8]:
                add(codec,1,0,cut,len(data)+16,0,data)
            for cap in [0,1,2,3,5,10,len(data)-2,len(data)]:
                add(codec,1,0,len(data)*8,cap,0,data)
            add(codec,3,0,len(data)*8,len(data)+16,0,data)
    return b"".join(rows), len(rows)


def check(stock, checked, samples, cc):
    nm = subprocess.check_output(["nm","-u",checked/"libavcodec/cbs_sei.o"],text=True)
    used = {w.lstrip("_") for w in nm.split() if w.lstrip("_").startswith("vive_csei_")}
    if used != {"vive_" + r for r in ROOTS}:
        raise ValueError(f"unexpected registered roots {used}")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        reference = stock / "ffmpeg"
        if any(w.lstrip("_").startswith("vive_seim_") for w in nm.split()):
            # The outer message provider corrects prefix SEI placement at the
            # first IDR. Pair this configuration with that same native fix.
            from cbs.sei_messages.check import native_fix
            obj = native_fix(stock, tmp)
            cmd = link_line(stock)
            reference = tmp / "corrected-native-ffmpeg"
            cmd.insert(1, obj)
            cmd[cmd.index("-o") + 1] = reference
            subprocess.run(cmd, cwd=stock, check=True)
        data, count = tape()
        a, b = [subprocess.check_output([probe(build,tmp,name,cc)],input=data)
                for build,name in ((stock,"stock"),(checked,"checked"))]
        if a != b:
            i = next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
            c = a.rfind(b"case ",0,i)
            raise ValueError(f"case {a[c:c+49]!r} byte {i}: {a[i:i+90]!r} != {b[i:i+90]!r}")
        for expect in (b"fg_comp_model_value[c][i][j]", b"reserved_payload_extension_data",
                       b"fp_frame0_grid_position_x", b"dph_sei_picture_md5[c_idx][i]", b"ffi_duplicate_flag",
                       b"Invalid SEI user data unregistered payload.", b"current->data must be set for writing."):
            if expect not in a:
                raise ValueError(f"missing field or observation {expect!r}")
        print(f"{count} SEI cases matched {len(a)} bytes of traces, cursors, typed payloads and writes",flush=True)
        for fmt, filename, bsf in (
            ("h264","h264/frame-packing-output-order.h264","h264_metadata=sei_user_data=21c32284-d478-4328-a601-131114474baf+Vive"),
            ("hevc","hevc/atc-sei-reset.hevc","hevc_metadata=aud=insert"),
            ("vvc","vvc/frame-packing-sequence.vvc","vvc_metadata=aud=insert")):
            source = samples/filename
            outputs = []
            for executable in (reference, checked / "ffmpeg"):
                args = [executable,"-v","error","-f",fmt,"-i",source,"-map","0:v:0","-c","copy","-bsf:v",bsf,"-f",fmt,"pipe:1"]
                out = subprocess.check_output(args)
                if not out or out == source.read_bytes():
                    raise ValueError(f"no packet edit in {fmt}")
                outputs.append(out)
            if outputs[0] != outputs[1]:
                raise ValueError(f"{fmt} metadata rewrite differs")
            edited = outputs[0]
            if fmt == "h264":
                uuid = bytes.fromhex("21c32284d4784328a601131114474baf")
                if uuid + b"Vive" not in edited:
                    raise ValueError("missing registered H.264 user-data insertion")
            else:
                nals = [n for n in re.split(rb"\x00\x00\x00?\x01", edited) if len(n) > 1]
                aud = any((n[0] >> 1 & 63) == 35 for n in nals) if fmt == "hevc" else any(n[1] >> 3 == 20 for n in nals)
                if not aud:
                    raise ValueError(f"{fmt} output has no inserted AUD")
            print(f"{fmt}: {len(outputs[0])} equal bytes from registered metadata edit", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    args = p.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
