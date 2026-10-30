"""Compare original public HEVC BSF packets, hvcC cursors, injected failures and retained buffers."""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

START = b"\0\0\0\1"
INVALID = -1094995529
TYPES = (32,33,34,39,40)


def unit(kind, payload=b""):
    return bytes([kind << 1, 1])+payload


def hvcc(width, arrays):
    head=bytearray(23)
    head[0],head[21],head[22]=1,0xfc | width-1,len(arrays)
    for kind, units in arrays:
        head+=bytes([kind|128])+len(units).to_bytes(2,"big")
        for item in units:
            head+=len(item).to_bytes(2,"big")+item
    return bytes(head)


def units(width, nals):
    return b"".join(len(n).to_bytes(width,"big")+n for n in nals)


def send(data, side=None):
    return "S:"+data.hex()+("" if side is None else ":"+side.hex())


def expected(items, extra):
    is_ps = lambda kind: 32 <= kind <= 34
    first_irap = next((i for i,t in enumerate(items) if 16 <= t <= 23),None)
    prepend = None
    if first_irap is not None:
        prepend = next((i for i,t in enumerate(items[:first_irap]) if is_ps(t)),first_irap)
    return b"".join((extra if i==prepend else b"")+START+unit(t,bytes([i])) for i,t in enumerate(items))


def cases():
    arrays=[(t,[unit(t,bytes([t,77]))]) for t in TYPES]
    arrays[1][1].append(unit(33,b"another"))
    extra=b"".join(START+n for _,items in arrays for n in items)
    for width in range(1,5):
        cfg=hvcc(width,arrays)
        for kinds in ([],[16],[23,16],[39,8],[32,33,34],[39,32,33,34,16],[40,34,19,20],
                      [19,32,34],[8,33,40,22],[32,39,32,41,21],[15,24,32],[0,63],
                      [16,40,32,23,34],[39,15,40,33,8,19],[34,30,20],[32,33,34,39,40]):
            nals=[unit(t,bytes([i])) for i,t in enumerate(kinds)]
            packed=units(width,nals)
            yield ("wire",width,kinds),cfg,["R",send(packed),send(packed),"H","F",
                  send(packed,hvcc(5-width,[])),"H","E","R","X","T","L","U","L"],None, [expected(kinds,extra)]*2
        for type_byte in (b"\xfe\x00",b"\xa0\x00",b"\x00\x00",b"\x7e\xff"):
            payload=units(width,[type_byte])
            kind=type_byte[0]>>1 & 63
            wire=(extra if 16<=kind<=23 else b"")+START+type_byte
            yield ("uninterpreted-header",width,type_byte.hex()),cfg,[send(payload),"H","X","T"],None,[wire]
        for bad in (b"\x01",b"\xff"*width,bytes(width),units(width,[b"x"]),units(width,[b""]),
                    units(width,[unit(32)])+b"\xff"*width,units(width,[unit(16)])+b"\xff"*width):
            # A lone byte can itself be a complete valid prefix only with a complete following NAL.
            yield ("malformed",width,bad.hex()),cfg,[send(bad),"R",send(units(width,[unit(16)])),"H","X","T"],None,[extra+START+unit(16)]
        plain=units(width,[unit(16),unit(34),unit(22)])
        for side in (b"",b"\x01",b"\x00\x00\x01",hvcc(5-width,[(39,[unit(39,b"replacement")])] )):
            yield ("side",width,side.hex()),cfg,[send(plain,side),"H","X","T"],None,[extra+START+unit(16)+START+unit(34)+START+unit(22)]
    for length in (0,1,2,3,4,6,15,21,22):
        cfg=(b"\xab"*length if length else b"")
        yield ("short-pass",length),cfg,[send(b"\xa0",b"\x01\xfe"),"H","F","X","T"],None,[b"\xa0"]
    for pfx in (b"\0\0\1",START):
        cfg=pfx+b"x"*30
        yield ("annex-pass",pfx.hex()),cfg,[send(b"\x03\x00"),"H","X","T"],None,[b"\x03\x00"]
    for name,arr in (("empty",[]),("duplicate",[(32,[b"X",b"X"]),(32,[b"onemore"])]),
                     ("mixed",[(32,[]),(39,[unit(4)]),(40,[b"Y"])])):
        cfg=hvcc(4,arr)
        yield ("config",name),cfg,[send(units(4,[unit(17)])),"H","X","T"],None,[b"".join(START+u for _,lst in arr for u in lst)+START+unit(17)]
    cfg=hvcc(4,arrays)
    for length in range(23,len(cfg)):
        yield ("cut",length),cfg[:length],[],None,None
    for raw in (hvcc(4,[(18,[])]),hvcc(4,[(41,[unit(32)])]),hvcc(4,[(32,[b""])])):
        yield ("invalid-config",raw.hex()),raw,[],None,None
    last=bytearray(hvcc(4,[]));last[22]=1
    for tail in (bytes([32]),bytes([32,127]),bytes([32,0,0])):
        yield ("short-count",tail.hex()),bytes(last)+tail,[send(units(4,[unit(16)])),"H","X","T"],None,[START+unit(16)]
    for n in range(1,7):
        yield ("header-fail",n),cfg,[],"b"+str(n),None
    for stage in ("g1","g2","p1","o1"):
        long=units(4,[unit(16),unit(5,b"x"*512)])
        yield ("packet-fail",stage),cfg,[send(long),"!"+stage,"R","L",send(units(4,[unit(16)])),"H","X","T","U"],None,[extra+START+unit(16)]
    for first, expected_code in ((16,-12),(34,INVALID)):
        data=units(4,[unit(first)])+b"\0\0\xff\xff"
        yield ("fault-order",first,expected_code),cfg,[send(data),"!g1","R","X"],None,[]


def compile_client(product, exe, san):
    flags=client_link(product)
    flags[flags.index("ffprobe_g")]=str(exe)
    names=("av_new_packet","av_packet_copy_props","av_fast_realloc","av_reallocp","av_grow_packet")
    subprocess.run([flags[0],*(["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if san else []),
                    "-DANNEXB_TEST_HEVC","-I.","-Isrc",HERE.parent/"h264_annexb/client.c",
                    *["-Wl,--wrap="+n for n in names],*flags[1:]],cwd=product,check=True)


def check(base,work,san):
    tools=[]
    for name in ("stock","vive"):
        exe=work/("client-"+name)
        compile_client(base/name,exe,san)
        tools.append(exe)
    counts=Counter()
    with gzip.open(work/"public.jsonl.gz","wt") as log:
        for label,cfg,ops,fault,want in cases():
            env=os.environ|(dict(ANNEX_INIT_FAULT=fault) if fault else {})
            runs=[subprocess.run([exe,cfg.hex(),*ops],capture_output=True,env=env,timeout=15) for exe in tools]
            traces=[(r.returncode,r.stdout,re.sub(rb" @ 0x[0-9a-fA-F]+",b" @ context",r.stderr)) for r in runs]
            assert traces[0]==traces[1] and not traces[0][0],(label,traces)
            split=[l.split("\t") for l in runs[0].stdout.decode().splitlines()]
            by=lambda k:[l for l in split if l[0]==k]
            assert all(row[2:]==["1","1"] for row in by("D"))
            assert all(row[1]==row[2] and row[9]=="1/1000" for row in by("P")+by("T"))
            outputs=[bytes.fromhex(row[13]) for row in by("P")]
            if want is not None:
                assert outputs==want,(label,outputs,want,split)
            if label[0]=="side":
                assert any(x.split("=")[-1]==label[2] for x in by("P")[0][12].split(",")[:-1]),(label,split)
            if label[0] in ("short-pass","annex-pass"):
                assert by("P")[0][10]=="1"
            if label[0]=="header-fail":
                assert by("I")[0][1:]==["-12","1"],(label,split)
            if label[0]=="packet-fail":
                assert by("R")[0][1:]==["-12","1"],(label,split)
            if label[0]=="fault-order":
                assert int(by("R")[0][1])==label[2],(label,split)
            if label[0]=="invalid-config":
                assert int(by("I")[0][1])==INVALID
            counts.update(contexts=1,sends=len(by("S")),receives=len(by("R")),produced=len(outputs),
                          payload=sum(map(len,outputs)),held=len(by("T")),held_bytes=sum(len(bytes.fromhex(r[13])) for r in by("T")),owners=len(by("D")))
            print(json.dumps(dict(case=label,config=cfg.hex(),operations=ops,fault=fault,trace=runs[0].stdout.decode(),
                                  log=traces[0][2].decode())),file=log)
    return counts


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--sanitize",action="store_true")
    a=p.parse_args();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
    result=check(a.build.resolve(),w,a.sanitize)
    (w/"public.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
