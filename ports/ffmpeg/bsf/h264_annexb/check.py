"""Run public Annex B filter ownership, byte streams, cache changes and FATE inputs."""
import argparse
from collections import Counter
import gzip
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link

SPS = [bytes.fromhex("6742001eac"), bytes.fromhex("6764001ffc")]
PPS = [bytes.fromhex("68ce31"), bytes.fromhex("68ee42")]
START = bytes.fromhex("00000001")
IDR = b"\x65\x80\x15"
SEI = b"\x06\x00\xc0"


def avcc(width, sps, pps):
    def sets(units):
        return b"".join(len(u).to_bytes(2, "big") + u for u in units)
    return bytes((1,66,0,30,0xfc | (width-1),0xe0 | len(sps))) + sets(sps) + bytes([len(pps)]) + sets(pps)


def nals(width, *units):
    return b"".join(len(n).to_bytes(width, "big") + n for n in units)


def send(data, side=None):
    return "S:" + data.hex() + ("" if side is None else ":" + side.hex())


def inputs():
    for width in range(1,5):
        for ns in (0,1,2):
            for np in (0,1,2):
                config = avcc(width, SPS[:ns], PPS[:np])
                units = (b"", b"\x09\xf0", SEI, IDR, b"\x65\x00", b"\x65\x80",
                         b"\x41\xa1", b"\x65\x80", b"\x0c\x11")
                yield ("picture",width,ns,np), config, [
                    "R", send(nals(width, *units)), send(nals(width, b"\x41\x00")), "H",
                    send(nals(width, b"\x41\x22", IDR)), "H", "R", "L", "E", "R","X","T","U","L"], None
                yield ("cache",width,ns,np), config, [send(nals(width, PPS[1], SPS[1], PPS[0], SPS[0], IDR)),
                    "H", "F", send(nals(width, IDR)), "H", send(nals(width, SEI)), "R","E","R","X","T","U"], None
        base = avcc(width, SPS[:1], PPS[:1])
        for kind in (1,5,6,7,8,9,12,0x85,0x86,0x87):
            for next_byte in (b"", b"\x00", b"\x80"):
                yield ("short",width,kind,next_byte.hex()), base, [
                    send(nals(width, IDR, bytes((kind,))+next_byte)), "H","F",
                    send(nals(width, bytes((kind,))+next_byte, b"\x01")), "H", "E","R","X","T","U"], None
        for data in (b"", bytes(width), bytes(width-1), b"\xff"*width,
                     nals(width,SPS[1]) + b"\xff"*width, nals(width,PPS[1])+b"\xff"*width):
            yield ("malformed",width,data.hex()), base, [send(data), "R", send(nals(width,IDR)), "H","X","T","U"], None
        for alt in (b"", b"\x02\x01", b"\x01", avcc(width,[],[]), avcc(width,SPS[1:],PPS[1:]),
                    avcc(5-width,SPS[1:],PPS[1:]), avcc(5-width,SPS[1:],[])[:-1]):
            width2 = (alt[4] & 3) + 1 if len(alt) >= 7 else width
            yield ("replace",width,alt.hex()), base,[send(nals(width2,IDR),alt),"H", "L", "F",
                send(nals(width2,SEI)),"H","X","T","L","U"], None
    for original in (b"",START,b"\x00\x00\x01",b"\x00\x00\x01\x67\x42", START+SPS[0]):
        yield ("pass",original.hex()),original,[send(b"\xcc\xf0\x01"),"H",send(b"\xaa",b"\x02"),"R",
            send(nals(2,IDR),avcc(2,SPS[:1],PPS[:1])),"H","F","E","R","X","T","U"],None
    full = avcc(4,SPS,PPS)
    for length in range(1,len(full)):
        yield ("init-cut",length),full[:length],[],None
    for special in (avcc(4,[b""],[b""]),full+b"\xde\xad",avcc(2,[],[])):
        yield ("init-special",special.hex()),special,[],None
    for fault in ("a1","p1"):
        yield ("packet-fault",fault),full, [send(nals(4,IDR)), "!"+fault, "R","L",
            send(nals(4,IDR)), "H","F","X","T","U"],None
    for fault in ("b1","b2","b3","b4","c1","c2"):
        yield ("init-fault",fault),full,[],fault
    broken = full[:-1]
    for threshold, expected in ((1,-12),(2,-12),(3,-12),(4,-1094995529)):
        yield ("mixed-fault",threshold,expected),broken,[],"b"+str(threshold)
    for fault in ("c1","c2"):
        yield ("in-band-fault",fault),full, [send(nals(4,SPS[0],PPS[0],IDR)),
                "!"+fault,"H",send(nals(4,IDR)),"H","X","T","U"],None


def compile_client(product, exe, san):
    flags = client_link(product)
    flags[flags.index("ffprobe_g")] = str(exe)
    wrapped = ["av_new_packet","av_packet_copy_props","av_fast_realloc","av_reallocp"]
    subprocess.run([flags[0], *(["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if san else []),
                    "-I.","-Isrc",HERE/"client.c",*["-Wl,--wrap="+n for n in wrapped],*flags[1:]],cwd=product,check=True)


def check_client(products, work, san):
    tools = []
    for name,path in products:
        exe=work/("client-"+name)
        compile_client(path,exe,san)
        tools.append(exe)
    counts=Counter()
    with gzip.open(work/"public.jsonl.gz","wt") as rows:
        for label,config,ops,fault in inputs():
            env=os.environ.copy()
            if fault:
                env["ANNEX_INIT_FAULT"]=fault
            results=[subprocess.run([exe,config.hex(),*ops],capture_output=True,env=env,timeout=15) for exe in tools]
            parsed=[(r.returncode,r.stdout,re.sub(rb" @ 0x[0-9a-fA-F]+",b" @ context",r.stderr)) for r in results]
            assert len(set(parsed))==1 and parsed[0][0]==0,(label,parsed)
            trace=results[0].stdout.decode().splitlines()
            split=[r.split("\t") for r in trace]
            by=lambda tag:[r for r in split if r[0]==tag]
            assert all(r[2:]==["1","1"] for r in by("D"))
            for r in by("P")+by("T"):
                assert r[1]==r[2] and int(r[3])==3403+int(r[1]) and int(r[4])==-702+int(r[1])
                assert r[5]=="333" and r[9]=="1/1000"
            if label[0]=="picture":
                first=by("P")[0]
                data=bytes.fromhex(first[13])
                head=b"\0\0\0\1\x09\xf0"
                assert data.startswith(head + b"".join(START+u for u in SPS[:label[2]]+PPS[:label[3]])+b"\0\0\1"+SEI)
            elif label[0]=="init-cut":
                assert by("I")[0][1] == "-1094995529"
            elif label[0]=="init-fault":
                assert by("I")[0][1:]==["-12","1"]
            elif label[0]=="mixed-fault":
                assert int(by("I")[0][1])==label[2]
            elif label[0]=="packet-fault":
                assert by("R")[0][1:]==["-12","1"]
            elif label[0]=="pass":
                assert by("P")[0][10]=="1"
            counts.update(contexts=1,sends=len(by("S")),receives=len(by("R")),packets=len(by("P")),
                          payload=sum(len(bytes.fromhex(r[13])) for r in by("P")),held=len(by("T")),
                          held_bytes=sum(len(bytes.fromhex(r[13])) for r in by("T")),owners=len(by("D")))
            print(json.dumps(dict(case=label,config=config.hex(),ops=ops,fault=fault,trace=trace,
                                  log=parsed[0][2].decode())),file=rows)
    return counts


def recovery(work):
    # Probe upstream's failed replacement separately; stock has undefined
    # behavior after it keeps a new cache length with the old allocation.
    def no_core():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    rows=[]
    for part in (1,2):
        config=avcc(4,SPS[:1],PPS[:1])
        fresh=avcc(4,[SPS[1]+(b"x"*512 if part==1 else b"")],
                     [PPS[1]+(b"y"*512 if part==2 else b"")])
        args=[config.hex(),send(nals(4,IDR),fresh),"!m"+str(part),"R",send(nals(4,IDR)),"H","X","T","U"]
        for arm in ("stock","vive"):
            r=subprocess.run([work/("client-"+arm),*args],capture_output=True,text=True,
                             timeout=15,preexec_fn=no_core)
            rows.append(dict(arm=arm,failed_set=part,ops=args,rc=r.returncode,stdout=r.stdout,stderr=r.stderr))
            if arm=="vive":
                assert r.returncode==0 and not r.stderr,r
                trace=[line.split("\t") for line in r.stdout.splitlines()]
                assert [x[1] for x in trace if x[0]=="R"]==["-12","0"]
                expected=(START+SPS[0]+START+PPS[0]+b"\x00\x00\x01"+IDR).hex()
                assert [x[13] for x in trace if x[0] in ("P","T")]==[expected,expected]
    (work/"allocator-recovery.json").write_text(json.dumps(rows,indent=2)+"\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build",type=Path,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--recovery",action="store_true",help="record failed-cache stock and Vive processes separately")
    a=p.parse_args()
    w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
    counts=check_client([(m,a.build.resolve()/m) for m in ("stock","vive")],w,a.sanitize)
    if a.recovery:
        recovery(w)
    (w/"public.json").write_text(json.dumps(counts,indent=2)+"\n")
    print(json.dumps(counts))
