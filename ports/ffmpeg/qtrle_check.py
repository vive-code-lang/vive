"""Check 24-bit QuickTime Animation packet safety and real inter-frame decoding."""
import argparse
import ctypes as ct
import json
import os
from pathlib import Path
import random
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
UP = HERE/"upstream"
sys.path.insert(0, str(UP))
from qtrle_build import OUT
from build import PIN, REPO
from qoi_upstream_check import link_line

WORD, PTR, SIZE = ct.c_uint64, ct.c_void_p, ct.c_size_t
SENTINEL = 0xfebaddad


def chunk(body, first=None, lines=0, tag=0):
    header = struct.pack(">H",0 if first is None else 8)
    if first is not None:
        header += struct.pack(">4H",first,0,lines,0)
    return struct.pack(">I",(4+len(header)+len(body))|tag) + header + body


def literal(pixels):
    return bytes([len(pixels)//3])+pixels


def repeat(n, color):
    return bytes([256-n])+color


def frames():
    w,h = 5,4
    key = bytes((y*45+x*9+c for y in range(h) for x in range(w) for c in range(3)))
    base = lambda y: key[y*w*3:(y+1)*w*3]
    key_pkt = chunk(b"".join(b"\1"+literal(base(y))+b"\xff" for y in range(h))+b"\0")
    red,green,blue = b"\xe1\x12\x43",b"\x05\xf5\xa7",b"\xd1\xdf\xf7"
    delta = bytearray(key)
    for x in (1,2):
        delta[(w+x)*3:(w+x+1)*3] = red
    delta[(w+4)*3:(w+5)*3] = green
    delta[(2*w+3)*3:(2*w+4)*3] = blue
    delta_pkt = chunk(b"\2"+repeat(2,red)+b"\0\2"+literal(green)+b"\xff"
                      +b"\4"+literal(blue)+b"\xff\0",1,2,0x80000000)
    follow = bytearray(delta)
    follow[:3]=green
    key2 = blue*w*h
    return w,h,{"key":key_pkt,"delta":delta_pkt,"duplicate":chunk(b"\0"),
                "bad":chunk(b"\1"+literal(red)+b"\xff\1\xfe\x20",1,2),
                "follow":chunk(b"\1"+literal(green)+b"\xff\0",0,1),
                "key2":chunk((b"\1"+repeat(w,blue)+b"\xff")*h+b"\0")}, {
                    "key":key,"delta":bytes(delta),"follow":bytes(follow),"key2":key2}


class Direct:
    def __init__(self, root, tmp):
        source = root/"link/qtrle_rgb24.c"
        so = tmp/"qtrle.so"
        subprocess.run([os.environ.get("CC","cc"),"-O3","-std=c11","-shared","-fPIC","-I",
                        REPO/"core/runtime",source,"-o",so],check=True)
        self.lib = ct.CDLL(str(so))
        self.decode = self.lib.vive_qtrle_rgb24
        self.decode.argtypes = [PTR,SIZE,PTR,SIZE,*([WORD]*4),ct.POINTER(WORD)]
        self.decode.restype = ct.c_bool

    def call(self, data, frame, offset, length, w,h,pitch,flip, expected):
        before = bytes(frame)
        out = WORD(SENTINEL)
        address = ct.addressof((ct.c_ubyte*len(frame)).from_buffer(frame))+offset
        ok = self.decode(data,len(data),address,length,w,h,pitch,flip,ct.byref(out))
        assert ok == (expected is not None), (data.hex()[:120],expected,ok)
        if not ok:
            assert out.value == SENTINEL and bytes(frame)==before
        else:
            assert out.value == expected


def direct_checks(d):
    w,h,packets,expected = frames()
    count = 0
    for flip in (0,1):
        pitch,depth,guard = 21,3,11
        extent = (h-1)*pitch+w*depth
        buf = bytearray([0xa5])*(guard+extent+guard)
        def contents(rgb):
            wanted = bytearray([0xa5])*len(buf)
            for y in range(h):
                physical = (h-1-y if flip else y)*pitch+guard
                wanted[physical:physical+w*3] = rgb[y*w*3:(y+1)*w*3]
            assert buf == wanted
        for name,result,pixels in [("key",2,"key"),("delta",1,"delta"),("duplicate",0,"delta"),
                                   ("bad",None,"delta"),("follow",1,"follow"),("key2",2,"key2")]:
            d.call(packets[name],buf,guard,extent,w,h,pitch,flip,result)
            contents(expected[pixels]);count+=1
        short = chunk(b"\x01"+literal(b"ABC")+b"\xff",0,1)
        malformed = [chunk(b"\x07\xff\0",0,1), chunk(b"\1\0\0\xff\0",0,1),
                     chunk(b"\1\0\x07\xff\0",0,1),chunk(b"\1"+repeat(6,b"xyz")+b"\xff\0",0,1),
                     chunk(b"\1"+literal(b"abc"*6)+b"\xff\0",0,1),chunk(b"\1\xfe\x42",0,1),
                     chunk(b"\1\x02abc",0,1),chunk(b"\1\x01abc",0,1),chunk(b"\0x",0,1),
                     chunk(b"\1\xff",4,1),struct.pack(">IH",12,8)+bytes(6),b"\0\0\0\x0e\0\x08",
                     packets["key"][:-1],b"\0\0\0\x02",b"\0\0"]
        for packet in malformed:
            d.call(packet,buf,guard,extent,w,h,pitch,flip,None);count+=1
        for dims in [(extent-1,w,h,pitch,flip),(extent,w,h,w*3-1,flip),(extent,w,h,pitch,2),
                     (extent,w,0,pitch,flip),(extent,1<<63,h,pitch,flip)]:
            length,ww,hh,pp,ff=dims
            d.call(short,buf,guard,length,ww,hh,pp,ff,None);count+=1
        for packet in [struct.pack(">I",4),chunk(b"",2,0),chunk(b"\1\xff\0",1,1),
                       chunk(b"\0",1,2),packets["duplicate"]+b"external padding"]:
            d.call(packet,buf,guard,extent,w,h,pitch,flip,0);count+=1
    rng = random.Random(2400)
    for _ in range(60):
        w = rng.choice([1,2,17,128,255,320])
        h = rng.randrange(1,8)
        color = lambda: bytes(rng.randrange(256) for _ in range(3))
        image = bytearray(rng.randbytes(w*h*3))
        wanted = bytearray(image)
        rows = bytearray()
        writes = 0
        for y in range(h):
            x = rng.randrange(min(w,254)+1)
            rows.append(x+1)
            while x<w:
                kind = rng.randrange(4)
                if kind==0:
                    break
                n = rng.randrange(1,min(w-x,127)+1)
                if kind==1:
                    rows.extend((0,n+1))
                else:
                    if kind==2 and n>=2:
                        pixel=color(); data=pixel*n; rows.extend(repeat(n,pixel))
                    else:
                        data=bytes(rng.randrange(256) for _ in range(3*n));rows.extend(literal(data))
                    wanted[3*(y*w+x):3*(y*w+x+n)]=data; writes+=n
                x+=n
            rows.append(255)
        expected = 0 if writes==0 else 2 if writes==w*h else 1
        d.call(chunk(rows+b"\0"),image,0,len(image),w,h,w*3,0,expected)
        assert image==wanted
        count+=1
    # A signed opcode of -128 repeats 128 pixels; a positive opcode tops out at 127.
    line = b"\1"+repeat(128,b"abc")+literal(b"XYZ"*127)+b"\xff\0"
    buf=bytearray(255*3)
    d.call(chunk(line),buf,0,len(buf),255,1,765,0,2)
    assert buf == b"abc"*128+b"XYZ"*127
    return count+1


def build_api(build,tmp,mode):
    config = dict(line.split("=",1) for line in (build/"ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    out = tmp/(mode+"-api")
    args = [os.environ.get("CC","cc"),"-O2","-std=c11","-I",build,"-I",build/"src",UP/"qtrle_api.c",
            build/"libavcodec/libavcodec.a",build/"libavutil/libavutil.a"]
    if mode=="vive":
        args+=["-L"+str(build.parent/"link")]
    for lib in ("avcodec","avutil"):
        args+=shlex.split(config["EXTRALIBS-"+lib])
    subprocess.run([*args,"-o",out],check=True)
    return out


def check_history(build,tmp,mode,negative):
    w,h,packets,expected = frames()
    folder = tmp/f"{mode}-history-{negative}";folder.mkdir()
    for name,source in packets.items():
        (folder/(name+".pkt")).write_bytes(source)
    binary = build_api(build,tmp,mode)
    run = subprocess.run([binary,folder,str(int(mode=="vive")),str(int(negative)),str(w)],capture_output=True)
    assert run.returncode == 0,(run.stdout,run.stderr,run.returncode)
    status = dict((name,int(n)) for name,n in (line.split() for line in run.stdout.decode().splitlines()))
    for name,source in [("key","key"),("delta","delta"),("duplicate","delta"),("key2","key2"),
                        ("held-key","key"),("held-delta","delta")]:
        assert (folder/(name+".rgb")).read_bytes()==expected[source],name
    if mode=="vive":
        for name,source in [("after-bad","delta"),("follow","follow")]:
            assert (folder/(name+".rgb")).read_bytes()==expected[source],name
    stock_partial = (folder/"bad.rgb").exists() and (folder/"bad.rgb").read_bytes()!=expected["delta"]
    return {"variant":mode,"negative_stride":negative,"status":status,"published_partial_bad_frame":stock_partial}


def movie_frames(w,h):
    src = bytearray((x*41+y*17+c*83) & 255 for y in range(h) for x in range(w) for c in range(3))
    result = [bytes(src)]
    for k in range(1,13):
        if k not in (2,6,9):
            for y in range((k*3)%(h-3),(k*3)%(h-3)+3):
                for x in range((k*7)%(w-8),(k*7)%(w-8)+8):
                    off=(y*w+x)*3
                    src[off:off+3] = bytes(((k*11)&255,(y*19)&255,(k+x//4)&255))
        result.append(bytes(src))
    return result


def cmd(*args, data=None):
    result = subprocess.run(args,input=data,capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def check_movie(stock,vive,tmp,w,h):
    original=movie_frames(w,h); path=tmp/f"predict-{w}.mov"
    cmd(stock/"ffmpeg","-v","error","-f","rawvideo","-pix_fmt","rgb24","-s",f"{w}x{h}","-r","11",
        "-i","pipe:0","-c:v","qtrle","-threads","1","-pix_fmt","rgb24","-g","5",path,data=b"".join(original))
    info=json.loads(cmd(stock/"ffprobe","-v","error","-select_streams","v:0","-show_entries",
                        "packet=pos,size,flags:stream=codec_name,pix_fmt,width,height","-of","json",path))
    stream, data = info["streams"][0], path.read_bytes()
    assert stream=={"codec_name":"qtrle","width":w,"height":h,"pix_fmt":"rgb24"}
    types=[]
    for pkt in info["packets"]:
        buf=data[int(pkt["pos"]):int(pkt["pos"])+int(pkt["size"])]
        flag="key" if "K" in pkt["flags"] else "delta"
        if len(buf)<8: flag="duplicate"
        elif int.from_bytes(buf[4:6],"big")&8: flag="partial-line delta"
        types.append(flag)
    assert types.count("duplicate")>=2 and "partial-line delta" in types and types.count("key")>=2,types
    for build in (stock,vive):
        output=cmd(build/"ffmpeg","-v","error","-xerror","-threads","1","-i",path,"-map","0:v:0",
                   "-fps_mode","passthrough","-pix_fmt","rgb24","-f","rawvideo","pipe:1")
        assert output==b"".join(original),build
    return {"width":w,"height":h,"frames":len(original),"bytes":len(output),"packet_kinds":types},path


def prove_dispatch(vive,tmp,movie):
    source, obj, exe = tmp/"reject.c",tmp/"reject.o",tmp/"ffmpeg-reject"
    source.write_text('''#include <stdio.h>
#include "qtrle_vive.h"
bool vive_qtrle_rgb24_pass(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t w,uint64_t h,
                           uint64_t p,uint64_t f,uint64_t paint,uint64_t *out) {
    fputs("checked QTRLE refused\\n",stderr); return false;
}
''')
    link=link_line(vive)
    subprocess.run([link[0],"-std=c11","-I",UP,"-c",source,"-o",obj],check=True)
    link[link.index("ffmpeg_g")]=str(exe);link.insert(link.index("-lvive_qtrle"),str(obj))
    subprocess.run(link,cwd=vive,check=True)
    out=subprocess.run([exe,"-v","error","-xerror","-i",movie,"-f","rawvideo","pipe:1"],capture_output=True)
    assert out.returncode and not out.stdout and b"checked QTRLE refused" in out.stderr


def sanitized(root,tmp):
    executable=tmp/"qtrle-guard"
    subprocess.run([os.environ.get("CC","clang"),"-std=c11","-O1","-g","-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all","-I",UP,"-I",REPO/"core/runtime",UP/"qtrle_guard.c",
                    root/"link/qtrle_rgb24.c","-o",executable],check=True)
    subprocess.run([executable],check=True)
    return 4096


def fate(build,samples):
    cases=[("vsynth1-qtrle",build/"tests/data/fate/vsynth1-qtrle.mov",[])]
    if samples is not None:
        movie=samples/"qtrle/aletrek-rle.mov"
        if not movie.is_file():
            raise ValueError(f"missing official FATE sample {movie}")
        cases.append(("qtrle-24bit",movie,["SAMPLES="+str(samples)]))
    receipts={}
    for name,movie,extra in cases:
        subprocess.run(["make","KEEP_FILES=1",*extra,"fate-"+name],cwd=build,check=True)
        receipt=(build/"tests/data/fate"/(name+".rep")).read_text().strip()
        assert receipt.startswith(name+":0:"),receipt
        info=json.loads(cmd(build/"ffprobe","-v","error","-select_streams","v:0","-count_frames",
                            "-show_entries","stream=codec_name,pix_fmt,width,height,nb_read_frames",
                            "-of","json",movie))["streams"][0]
        assert info["codec_name"]=="qtrle" and info["pix_fmt"]=="rgb24",info
        receipts[name]={"receipt":receipt,**info}
    return receipts


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,default=OUT)
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--fate",action="store_true")
    p.add_argument("--samples",type=Path,help="also run fate-qtrle-24bit using this local FATE sample root")
    p.add_argument("--report",type=Path)
    args=p.parse_args(); root=args.out.resolve();stock=root/"stock";vive=root/"vive"
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        direct=direct_checks(Direct(root,tmp))
        history=[check_history(stock,tmp,"stock",False),check_history(vive,tmp,"vive",False),
                 check_history(vive,tmp,"vive",True)]
        movies=[]
        for w,h in [(37,11),(263,17)]:
            stats,path=check_movie(stock,vive,tmp,w,h);movies.append(stats)
        prove_dispatch(vive,tmp,path)
        report={"upstream_revision":PIN,"upstream_version":cmd(stock/"ffmpeg","-version").decode().splitlines()[0],
                "direct_cases":direct,"stateful_libavcodec":history,"mov":movies,"refusing_planner_verified":True}
        if args.sanitize: report["asan_ubsan_packets"]=sanitized(root,tmp)
        if args.fate or args.samples:
            samples=args.samples.resolve() if args.samples else None
            report["fate"]={mode:fate(root/mode,samples) for mode in ("stock","vive")}
            if samples:
                movie=samples/"qtrle/aletrek-rle.mov"
                frames=[cmd(build/"ffmpeg","-v","error","-xerror","-threads","1","-i",movie,
                            "-map","0:v:0","-fps_mode","passthrough","-pix_fmt","rgb24","-f","rawvideo","pipe:1")
                        for build in (stock,vive)]
                info=report["fate"]["stock"]["qtrle-24bit"]
                expected=info["width"]*info["height"]*3*int(info["nb_read_frames"])
                assert len(frames[0])==expected and frames[0]==frames[1]
                report["official_rgb24_pixels"]={"sample":"qtrle/aletrek-rle.mov","matched_bytes":expected}
        if args.report: args.report.write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps(report,indent=2))

