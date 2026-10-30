"""Grade vvcC, IRAP insertion and resource transfers through the registered public VVC filter."""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from upstream.avclient import client_link

START=b"\0\0\0\1"
INVALID=-1094995529
TYPES=(12,13,14,15,16,23,24)


def unit(kind,data=b""):
    return bytes((0,kind<<3|1))+data


def vvcc(width,arrays,ptl=None,pad=True):
    cfg=bytearray((0xf8|(width-1)<<1|bool(ptl),))
    if ptl:
        layers,missing,flags,profiles=ptl
        cfg+=((layers<<4)|3).to_bytes(2,"big")+bytes((0x5f,missing,0x53,0x45,0xc0))
        cfg+=bytes(range(max(0,missing-1)))
        if layers>1:
            cfg.append(flags)
        cfg.append(profiles)
        cfg+=bytes((n&255 for n in range(profiles*4)))+bytes.fromhex("015000b40019")
    cfg.append(len(arrays))
    for kind,items in arrays:
        cfg.append(kind|0x80)
        if kind not in (12,13):
            cfg+=len(items).to_bytes(2,"big")
        for data in items:
            cfg+=len(data).to_bytes(2,"big")+data
    if pad and len(cfg)<23:
        cfg+=bytes(23-len(cfg))
    return bytes(cfg)


def units(width,items):
    return b"".join(len(n).to_bytes(width,"big")+n for n in items)


def send(data,side=None):
    return "S:"+data.hex()+("" if side is None else ":"+side.hex())


def framed(items,extra):
    irap=any(7<=((n[1]>>3)&31)<=11 for n in items)
    first=next((i for i,n in enumerate(items) if n[1]>>3!=20),None) if irap else None
    return b"".join((extra if i==first else b"")+START+n for i,n in enumerate(items))


def cases():
    arr=[(kind,[unit(kind,bytes((kind,77)))]) for kind in TYPES]
    arr[3][1].append(unit(15,b"another"))
    extra=b"".join(START+p for _,ns in arr for p in ns)
    for width in range(1,5):
        cfg=vvcc(width,arr)
        for kinds in ([],[7],[11],[12],[6,12],[19,20,9],[20,20,19,7],[19,8,20,9],[23,15,11],
                      [14,15,16,19,20],[20,24,19,9,11],[20,20],[23,19,24,13],[31,20,1],
                      [0,6,8,11,24],[9,1,20],[20,12,13,15,7],[19,24,7,19]):
            ns=[unit(k,bytes((i,))) for i,k in enumerate(kinds)];data=units(width,ns)
            yield ("packet",width,kinds),cfg,["R",send(data),send(data),"H","F",send(data,b"\xaa"),"H","E","R","X","T","U","L"],None,[framed(ns,extra)]*2
        for hdr in (b"\xff\x38",b"\xfe\x58",b"\xff\xa7",b"\0\0",b"\x81\xff"):
            yield ("header-bits",width,hdr.hex()),cfg,[send(units(width,[hdr])),"H","X","T"],None,[framed([hdr],extra)]
        for bad in (b"\x01",b"\xff"*width,bytes(width),units(width,[b"x"]),
                    units(width,[unit(19)])+b"\xff"*width,units(width,[unit(7)])+b"\xff"*width):
            yield ("malformed",width,bad.hex()),cfg,[send(bad),"R",send(units(width,[unit(7)])),"H","X","T"],None,[extra+START+unit(7)]
        for side in (b"",b"\x01",START,vvcc(5-width,[(13,[unit(13)])])):
            yield ("side",width,side.hex()),cfg,[send(units(width,[unit(8)]),side),"H","X","T"],None,[extra+START+unit(8)]
    for ptl in ((0,0,0,0),(1,1,0,0),(2,2,0,1),(3,4,0xff,2),(7,17,0xd0,3),(7,63,0xff,18)):
        cfg=vvcc(3,arr,ptl)
        yield ("ptl",ptl),cfg,[send(units(3,[unit(20),unit(19),unit(10)])),"H","X","T"],None,[framed([unit(20),unit(19),unit(10)],extra)]
    for width in (0,1,2,6,21,22):
        cfg=b"\xff"*width
        yield ("short-pass",width),cfg,[send(b"\xfe",b"\x08"),"H","F","X","T"],None,[b"\xfe"]
    for prefix in (b"\0\0\1",START):
        cfg=prefix+b"\xc7"*31
        yield ("annex-pass",prefix.hex()),cfg,[send(b"\x82\x09"),"H","X","T"],None,[b"\x82\x09"]
    cfg=vvcc(4,arr,(4,6,0xbf,2))
    for i in range(23,len(cfg)):
        yield ("truncated-vvcC",i),cfg[:i],[],None,None
    for kind in (0,11,17,18,19,20,22,25,31):
        yield ("invalid-array",kind),vvcc(4,[(kind,[])]),[],None,None
    for k in (12,13,14,15,23):
        yield ("empty-unit",k),vvcc(4,[(k,[b""])]),[],None,None
    for fault in range(1,9):
        yield ("header-failure",fault),cfg,[],"b"+str(fault),None
    for fault in ("g1","g2","p1","o1"):
        data=units(4,[unit(20),unit(19,b"x"*512),unit(7)])
        yield ("packet-failure",fault),cfg,[send(data),"!"+fault,"R","L",send(units(4,[unit(8)])),"H","X","T","U"],None,[extra+START+unit(8)]
    for kind,code in ((7,-12),(11,-12),(19,INVALID),(20,INVALID)):
        malformed=units(4,[unit(kind)])+b"\0\0\xff\xff"
        yield ("fault-order",kind,code),cfg,[send(malformed),"!g1","R","X"],None,[]


def client(product,exe,san):
    flags=client_link(product);flags[flags.index("ffprobe_g")]=str(exe)
    wraps=("av_new_packet","av_packet_copy_props","av_fast_realloc","av_reallocp","av_grow_packet")
    subprocess.run([flags[0],*(["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if san else []),
                    "-DANNEXB_TEST_VVC","-I.","-Isrc",HERE.parent/"h264_annexb/client.c",
                    *["-Wl,--wrap="+x for x in wraps],*flags[1:]],check=True,cwd=product)


def check(build,work,san):
    tools=[]
    for name in ("stock","vive"):
        exe=work/("client-"+name);client(build/name,exe,san);tools.append(exe)
    counts=Counter()
    with gzip.open(work/"public.jsonl.gz","wt") as log:
        for label,cfg,ops,fault,wanted in cases():
            env=os.environ|{"ANNEX_DEBUG":"1"}|({"ANNEX_INIT_FAULT":fault} if fault else {})
            runs=[subprocess.run([exe,cfg.hex(),*ops],capture_output=True,env=env,timeout=20) for exe in tools]
            traces=[(r.returncode,r.stdout,re.sub(rb" @ 0x[0-9a-fA-F]+",b" @ context",r.stderr)) for r in runs]
            assert traces[0]==traces[1] and not traces[0][0],(label,traces)
            rows=[line.split("\t") for line in traces[0][1].decode().splitlines()];by=lambda tag:[r for r in rows if r[0]==tag]
            outputs=[bytes.fromhex(r[13]) for r in by("P")]
            assert all(r[2:]==["1","1"] for r in by("D"))
            assert all(r[1]==r[2] and r[9]=="1/1000" for r in by("P")+by("T"))
            if wanted is not None:assert outputs==wanted,(label,outputs,wanted)
            if label[0]=="side":assert any(k.split("=")[-1]==label[2] for k in by("P")[0][12].split(",")[:-1])
            if label[0] in ("annex-pass","short-pass"):assert by("P")[0][10]=="1"
            if label[0]=="header-failure":assert by("I")[0][1:]==["-12","1"]
            if label[0]=="packet-failure":assert by("R")[0][1:]==["-12","1"]
            if label[0]=="fault-order":assert int(by("R")[0][1])==label[2]
            if label[0] in ("invalid-array","empty-unit"):assert int(by("I")[0][1])==INVALID
            counts.update(contexts=1,sends=len(by("S")),receives=len(by("R")),packets=len(outputs),bytes=sum(map(len,outputs)),
                          held=len(by("T")),held_bytes=sum(len(bytes.fromhex(r[13])) for r in by("T")),owners=len(by("D")))
            print(json.dumps(dict(case=label,config=cfg.hex(),operations=ops,fault=fault,trace=traces[0][1].decode(),log=traces[0][2].decode())),file=log)
    return counts


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True);p.add_argument("--work",type=Path,required=True)
    p.add_argument("--sanitize",action="store_true");a=p.parse_args();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
    result=check(a.build.resolve(),w,a.sanitize);(w/"public.json").write_text(json.dumps(result,indent=2)+"\n");print(dict(result))
