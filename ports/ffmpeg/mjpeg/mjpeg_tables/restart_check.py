"""Compare true static DRI and external JPEG-LS readers with and without FFmpeg's input padding."""
import argparse
import json
from pathlib import Path
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from avutil.rational.build import recipe
from bsf.annexb_build import SAN
from upstream.avclient import client_link


def fixture(product, work, sanitize, extra_object=None):
    work.mkdir(parents=True)
    filename, objname = "src/libavcodec/mjpegdec.c", "libavcodec/mjpegdec.o"
    # Preserve the original object and its exact configured compile command.
    src = work/"reader.c"
    src.write_text((product/filename).read_text()+"\nint test_mjpeg_dri(MJpegDecodeContext *s);\n"
                   "int test_mjpeg_dri(MJpegDecodeContext *s) { return mjpeg_decode_dri(s); }\n")
    flags = recipe(product, filename, objname, " -o "+objname+" ")
    flags[flags.index(filename)] = str(src)
    flags.insert(1, "-Isrc/libavcodec")
    obj = work/"reader.o"
    for opt, val in (("-o",obj),("-MF",obj.with_suffix(".d")),("-MT",obj)):
        flags[flags.index(opt)+1] = str(val)
    subprocess.run(flags,cwd=product,check=True)
    link = client_link(product)
    exe = work/"client"
    link[link.index("ffprobe_g")] = str(exe)
    link[1:1] = [*(SAN if sanitize else ()), "-I.","-Isrc",str(HERE/"restart_client.c")]
    link.insert(link.index("-lavcodec"), str(obj))
    if extra_object:
        link.insert(link.index("-lavcodec"), str(extra_object))
    subprocess.run(link,cwd=product,check=True)
    return exe


def call(exe, kind, layout, file):
    p = subprocess.run([exe,kind,layout,file],capture_output=True)
    return p.returncode, p.stdout


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("stock","vive","work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--sanitize",action="store_true",help="instrument the selected client")
    a=p.parse_args()
    w=a.work.resolve()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    stock=fixture(a.stock.resolve(),w/"stock",False)
    vive=fixture(a.vive.resolve(),w/"vive",a.sanitize)
    records=[]
    dri=[b"",b"\x17",b"\x00\x02",b"\x00\x04",b"\x00\x04\xa5",
         b"\x00\x04\x00\x00",b"\x00\x04\xa5\x27",b"\x00\x04\xff\xffmore",b"\x00\x06\xff\xff"]
    scans=[bytes((i*13+1)&127 for i in range(n)) for n in (0,1,2,3,4,7,8,15,16,31,32,33,64,65)]
    scans += [b"xy\xff\x7fZ",b"xyz\xff\xd0tail",b"x\xff\xff\xda",b"\xff",b"ab\xff\xff"]
    for kind, cases in (("restart",dri),("scan",scans)):
        for i, data in enumerate(cases):
            file=w/"input"
            file.write_bytes(data)
            native=call(stock,kind,"padded",file)
            guard=call(stock,kind,"guard",file)
            checked=call(vive,kind,"guard",file)
            assert native[0]==checked[0]==0
            if kind=="restart":
                length=int.from_bytes(data[:2],"big") if len(data)>=2 else -1
                valid=length==4 and len(data)>=4
                interval=int.from_bytes(data[2:4],"big") if valid else 49157
                cursor=4 if valid else min(2,len(data))
                assert checked[1]==f"{0 if valid else -1094995529} {cursor} {interval}\n".encode()
                if len(data)>=4 or len(data)==2 and length!=4:
                    assert checked==native==guard
            else:
                assert checked==native
            records.append(dict(kind=kind,case=i,input=data.hex(),stock_padded=native[1].hex(),
                                stock_guard_status=guard[0],checked_guard=checked[1].hex()))
    (w/"results.json").write_text(json.dumps(records,indent=2)+"\n")
    print(len(records),"guarded readers;",sum(r["stock_guard_status"]<0 for r in records),"native signals")
