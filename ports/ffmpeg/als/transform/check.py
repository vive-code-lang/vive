"""Compare ALS channel graphs, binary32 residues and masked LZW against pinned FFmpeg."""
import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from als.transform.corrected_control import frame_source, mlz_source
from upstream.avclient import client_link
from upstream.registered_client import compile_recipe, registered_object
from upstream.packages.als_transform import package


def pack(*values):
    return b"".join(struct.pack(">I",v & 0xffffffff) for v in values)


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.n = 0

    def put(self, value, width):
        for bit in reversed(range(width)):
            if not self.n % 8: self.data.append(0)
            self.data[-1] |= ((value >> bit) & 1) << (7 - self.n % 8)
            self.n += 1

    def code(self, value, width=9):
        self.put(value, width)

    def align(self):
        self.put(0, (-self.n) % 8)

    def record(self):
        return pack(self.n) + self.data


def clients(stock, out, native):
    src = (stock/"src").resolve()
    overlay = out/"src"
    rel = Path("libavcodec/alsdec.c")
    mlz = Path("libavcodec/mlz.c")
    for name in (rel,mlz,Path("libavcodec/mlz.h")):
        dest=overlay/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((src/name).read_bytes())
    subprocess.run(["git","apply","--exclude=configure",HERE/"ffmpeg.patch"],cwd=overlay,check=True,
                   env={**os.environ,"GIT_CEILING_DIRECTORIES":str(out)})
    link=out/"link";archive=package.library(link,native,compile_recipe(stock,rel)[0],CORE/"runtime")
    flags=["-DCONFIG_LIBVIVE_ALS_TRANSFORM=1","-I"+str(link)]
    mlzobj=registered_object(stock,mlz,overlay/mlz,out/"mlz.o",*flags)
    corrected=out/"corrected"
    (corrected/rel).parent.mkdir(exist_ok=True,parents=True)
    (corrected/rel).write_text(frame_source((src/rel).read_text()))
    (corrected/mlz).write_text(mlz_source((src/mlz).read_text()))
    fixed_mlz=registered_object(stock,mlz,corrected/mlz,out/"fixed-mlz.o")
    result=[]
    for name,tree,extra in (("stock",src,[]),("reference-wire",corrected,[fixed_mlz]),("surface",overlay,[mlzobj,archive])):
        unit=out/(name+".c")
        unit.write_text(f'#include "{tree/rel}"\n#include "{HERE/"oracle.c"}"\n')
        obj=registered_object(stock,rel,unit,out/(name+".o"),*(flags if name=="surface" else ()))
        cmd=client_link(stock);at=cmd.index("ffprobe_g");exe=out/name
        cmd[at:at+1]=[exe,obj,*extra]
        subprocess.run(cmd,cwd=stock,check=True);result.append(exe)
    return result


def mlz_step(values,n,reset=1,corrupt=0):
    b=Bits(); width=9
    for code in values:
        b.code(code,width)
        if code in (256,32767): width=9
        elif code==(1<<width)-1: width+=1
    return pack(reset,n,corrupt)+b.record()


def channel(entries,channels,idx,stop=True):
    b=Bits();width=(channels-1).bit_length()
    def rice(v,k):
        raw = v if v>=0 else ~v
        high = raw >> (k-1)
        b.put((1<<high)-1,high);b.put(0,1);b.put(v>=0,1);b.put(raw,k-1)
    for master,t,seed in entries:
        b.put(0,1);b.put(master,width)
        if master>=channels:break
        if master!=idx:
            b.put(t!=0,1)
            for i in range(6 if t else 3):
                rice((seed*(i+1)%37)-18,2 if i==1 else 1)
            if t:
                b.put(t<0,1);b.put(abs(t)-3,5)
    if stop:b.put(1,1)
    b.align();return b.record()


def correlation(channels,n,rows,option=None):
    raw=[(i*0x9e3779b9) & 0xffffffff for i in range(channels*n)]
    return pack(channels,n,1,n if option is None else option,*raw)+b"".join(channel(r,channels,i) for i,r in enumerate(rows))


def float_step(raw, opts, random):
    b=Bits();b.put(0,32)
    use=any(x[0] is not None for x in opts);b.put(use,1)
    for ch,(acf,existing,hi,parta,shift,ac,bc) in enumerate(opts):
        rows=raw[ch]
        if use:
            b.put(not existing,1)
            if not existing:b.put(acf or 0,23)
        b.put(hi,2);b.put(shift is not None,1);b.put(parta,1)
        if shift is not None:b.put(shift,8)
        if parta:
            b.put(ac,1)
            for i,v in enumerate(rows):
                if not v:
                    val=0x80000000 | ((i*0x9e699+43) & 0xffffffff)
                    if ac:
                        for a in pack(val): b.code(a)
                    else:b.put(val,32)
        if hi:
            b.put(bc,1)
            for i,v in enumerate(rows):
                if not v:continue
                signed=(v&0xffffffff)-(1<<32) if v>>31 & 1 else v
                width=min(hi*8,23 if acf else 24-abs(signed).bit_length())
                if width<0:break
                m=(i*493013+3) & ((1<<width)-1)
                if bc:
                    n=(width+7)//8
                    for a in (m<<(n*8-width)).to_bytes(n,"big"): b.code(a)
                else:b.put(m,width)
        b.align()
    b.data[:4]=pack(len(b.data)-4)
    return pack(random,*(v for row in raw for v in row))+b.record()


def test(apps,out):
    passed={}
    def compare(kind,name,wire):
        def observe(exe):
            p=subprocess.run([exe,kind],input=wire,capture_output=True,check=True)
            return p.stdout,re.sub(rb"0x[0-9a-fA-F]+",b"PTR",p.stderr)
        results=[observe(exe) for exe in apps[1:]]
        if kind in ("correlation","no-memory"):
            assert observe(apps[0])==results[1],name
        if results[0]!=results[1]:
            for tag,(data,log) in zip(("stock","surface"),results):
                (out/(name+"."+tag+".bin")).write_bytes(data)
                (out/(name+"."+tag+".log")).write_bytes(log)
            first=next((i for i,(a,b) in enumerate(zip(results[0][0],results[1][0])) if a!=b),None)
            raise AssertionError((name,first,results[0][1][-200:],results[1][1][-200:]))
        passed[kind]=passed.get(kind,0)+1
        return results[1]
    values,_=compare("float-bits","arithmetic",b"")
    assert len(values)==400000
    output,_=compare("no-memory","dictionary-ENOMEM",b"")
    assert output==pack(-12)
    for codes,n in [([65,66,258,260],7),([65,258,66,256,17,257,65,66,258],10),
                    ([65,66,258,258,258],3),([65,256,66,257,258,260,67],12),
                    ([511,1023,2047,4095,8191,16383,32767,64],4),
                    ([10,11,511,87,258,257,259,260,261],13),([258,258,51],5)]:
        compare("mlz","codes-"+str(codes[:3]),pack(1)+mlz_step(codes,n))
    for corruption in range(1,5):
        _,errors=compare("mlz",f"dictionary-{corruption}",pack(1)+mlz_step([261,65,66],6,corrupt=corruption))
        assert b"MLZ" in errors
    _, errors=compare("mlz","dictionary-full",pack(1)+mlz_step([37]*35000,35000))
    assert b"Too many MLZ codes" in errors
    compare("mlz","persistent",pack(2)+mlz_step([65,66,258,67],5)+mlz_step([258,259,260,261,65],8,reset=0))
    for n in (2,3,8,33):
        for c in (2,3,6,16):
            rows=[[]]+[[(i-1,0,7)] for i in range(1,c)]
            compare("correlation",f"chain-{c}-{n}",correlation(c,n,rows))
            rows[0]=[(c-1,0,9)]
            compare("correlation",f"cycle-{c}-{n}",correlation(c,n,rows))
    for delta in (-7,-3,3,7,30):
        rows=[[(1,delta,11)],[(2,0,13),(0,0,17)],[(2,0,0)]]
        compare("correlation",f"lag-{delta}",correlation(3,33,rows))
        compare("correlation",f"short-{delta}",correlation(3,8,rows))
    compare("correlation","master-reject",correlation(3,12,[[(3,0,0)],[],[]]))
    _,events=compare("correlation","unterminated",correlation(2,14,[[(0,0,1),(0,0,1)],[]]))
    assert b"Damaged channel data" in events
    for channels in (1,2,6):
        n=31
        samples=[[0 if (i+ch)%4==0 else ((-1)**i)*(1+(i*i+ch)%523939) for i in range(n)] for ch in range(channels)]
        for acf in (0,1,0x155555,0x7fffff):
            for a,b in ((0,0),(1,0),(0,1),(1,1)):
                settings=[(acf or None,False,(ch+1)%4,True,117+ch,a,b) for ch in range(channels)]
                second=[(acf or None,True,(ch+2)%4,False,None,b,a) for ch in range(channels)]
                wire=pack(channels,n,2)+float_step(samples,settings,1)+float_step(samples,second,0)
                compare("float",f"float-{channels}-{acf}-{a}-{b}",wire)
    b=Bits();b.put(0,32);b.put(0,1)
    compare("float","short-flags",pack(2,2,1,1,0,1,2,3)+b.record())
    too_wide=[[0x40000000]]
    opts=[(None,False,3,False,127,False,False)]
    bad,_=compare("float","invalid-integer-width",pack(1,1,1)+float_step(too_wide,opts,1))
    assert struct.unpack_from(">i",bad)[0]<0
    silent=[[0]*9000]
    opts=[(None,False,0,True,127,True,False)]
    _,errors=compare("float","compressed-part-a-dictionary-full",pack(1,9000,1)+float_step(silent,opts,1))
    assert b"Error in MLZ decompression" in errors
    print("100,000 binary32 products and reconstructions;",passed,flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock",type=Path,required=True);cli.add_argument("--out",type=Path,required=True)
    cli.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    args=cli.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    test(clients(args.stock.resolve(),out,args.native.resolve()),out)
