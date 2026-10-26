"""Exercise registered stream selection and the public Ogg command on real files and pipes."""
import argparse
import json
import os
import platform
import random
import select
import struct
import subprocess
import tempfile
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check.py")))
run, success, source, page, split, mutate = (base[k] for k in ("run","success","source","page","split","mutate"))


def streams(stock, path, wire=None):
    data=success([stock.with_name("ffprobe"),"-v","error","-show_entries",
                  "stream=index,codec_type,codec_name,channels","-of","json",path],wire)
    return [(s["index"],s["codec_type"],s.get("codec_name"),s.get("channels")) for s in json.loads(data)["streams"]]


def make_mixed(stock,tmp):
    sources={}
    for ch in (1,2):
        flac,pcm=source(stock,tmp,f"flac{ch}",ch,12000,3395,192)
        sources[f"F{ch}"]=(flac,pcm)
        opus=tmp/f"opus{ch}.opus"
        success([stock,"-v","error","-f","s16le","-ac",str(ch),"-ar","48000","-i","-",
                 "-c:a","opus","-strict","experimental","-bitexact","-f","opus",opus],
                random.Random(ch+64).randbytes(8881*ch*2))
        sources[f"O{ch}"]=(opus,None)
    vorbis=tmp/"vorbis2.ogg"
    success([stock,"-v","error","-f","s16le","-ac","2","-ar","48000","-i","-","-c:a","vorbis",
             "-strict","experimental","-bitexact","-f","ogg",vorbis],random.Random(11).randbytes(4800*4))
    sources["V2"]=(vorbis,None)
    groups={}
    for a,b in (("O2","F1"),("O1","F2"),("F1","F2"),("F2","O2"),("V2","F1")):
        wire=success([stock,"-v","error","-i",sources[a][0],"-i",sources[b][0],"-map","0:a:0",
                      "-map","1:a:0","-c","copy","-bitexact","-serial_offset","165",
                      "-page_duration","1","-f","ogg","-"])
        groups[a+b]=wire
    # A registered Ogg Skeleton data stream makes the physical/audio distinction observable.
    skeleton=bytearray(64)
    skeleton[:8]=b"fishead\0"
    struct.pack_into("<HHQQQQ",skeleton,8,3,0,0,1,0,1)
    groups["SO2F1"]=page(777,0,2,0,[64],skeleton)+groups["O2F1"]+page(777,1,4,0,[0],b"")
    return sources,groups


def check_selection(app,stock,tmp,sources,groups):
    # Opus/Vorbis are indexed; only FLAC has a decoder in this command.
    cases={"O2F1":[(None,"O2"),("0:a:0","O2"),("0:a:1","F1"),("0:1","F1")],
           "O1F2":[(None,"F2"),("0:a:0","O1"),("0:a:1","F2")],
           "F1F2":[(None,"F2"),("0:a:0","F1"),("0:a:1","F2")],
           "F2O2":[(None,"F2"),("0:a:1","O2")],
           "V2F1":[(None,"V2"),("0:a:0","V2"),("0:a:1","F1")],
           "SO2F1":[("0:0","data"),("0:1","O2"),("0:2","F1"),("0:a:0","O2"),
                    ("0:a:1","F1"),("0:a:2","missing")]}
    rows=[]
    for name,tests in cases.items():
        wire=groups[name]; path=tmp/(name+".ogg"); path.write_bytes(wire)
        indexes=streams(stock,path)
        if name=="SO2F1":
            assert [(i,t) for i,t,_,_ in indexes]==[(0,"data"),(1,"audio"),(2,"audio")]
        for pipe in (False,True):
            via=wire if pipe else None
            for selector,expected in tests:
                args=["-v","error","-f","ogg","-i","pipe:0" if pipe else path]
                if selector:args+=["-map",selector]
                args+=["-f","s16le","pipe:1"]
                ref,got=run([stock,*args],via),run([app,*args],via)
                if expected.startswith("F"):
                    assert ref.returncode==got.returncode==0 and ref.stdout==got.stdout==sources[expected][1],(name,args,got.stderr)
                else:
                    assert got.returncode and not got.stdout
                    if expected[0] in ("O","V"):
                        assert ref.returncode==0 and ref.stdout and b"unsupported codec" in got.stderr
                    else:
                        assert ref.returncode and not ref.stdout
                rows.append(dict(group=name,transport="pipe" if pipe else "file",map=selector or "auto",
                                 selected=expected,pcm_bytes=len(got.stdout)))
    return rows


def end_granules(wire,serial):
    incomplete=bytearray()
    for p in split(wire):
        if struct.unpack_from("<I",p,14)[0]!=serial:continue
        n=p[26]; sizes=p[27:27+n]; pos=27+n
        last=max((i for i,length in enumerate(sizes) if length<255),default=-1)
        for i,length in enumerate(sizes):
            incomplete+=p[pos:pos+length];pos+=length
            if length==255:continue
            if incomplete[:1]==b"\xff":
                yield len(incomplete),struct.unpack_from("<Q",p,6)[0] if i==last else base["NONE"]
            incomplete.clear()


def check_granules(tool,stock,tmp,wire,ordinal,physical,serial):
    path=tmp/"granules.ogg";path.write_bytes(wire)
    expected=list(end_granules(wire,serial))
    assert expected
    for pipe in (False,True):
        src="-" if pipe else path; via=wire if pipe else None
        packets=base["probe"](stock,src,wire,ordinal)
        for mode,index in (("audio-packets",ordinal),("stream-packets",physical)):
            trace=base["rows"](base["command"](tool,mode,src,index,False,via))
            assert [(p,d,n) for _,p,d,_,n in trace]==packets
            assert [(n,g) for s,_,_,g,n in trace if s==serial]==expected
    return {"serial":serial,"audio_index":ordinal,"physical_index":physical,"frames":len(expected),
            "page_stamps":[None if g==base["NONE"] else g for _,g in expected]}


def normalized(wire):
    serials=[]
    canonical=[]
    for p in split(wire):
        serial=struct.unpack_from("<I",p,14)[0]
        if serial not in serials:serials.append(serial)
        checksum=struct.unpack_from("<I",p,22)[0]
        assert base["crc"](p[:22]+bytes(4)+p[26:])==checksum
        canonical.append(mutate(p,14,"<I",serials.index(serial)))
    return serials,b"".join(canonical)


def mux_checks(app,stock,tmp,sources,wire):
    one,two=sources["F1"][0],sources["F2"][0]
    args=["-v","error","-f","flac","-i",one,"-f","flac","-i",two,"-map","0:a:0","-map","1:a:0","-c","copy"]
    receipts=[]
    for exact in (True,False):
        for span in (1,1000000):
            opts=[*args,*(["-bitexact"] if exact else []),"-serial_offset","411","-page_duration",str(span),"-f","ogg","-"]
            a,b=success([app,*opts]),success([stock,*opts])
            sa,ca=normalized(a); sb,cb=normalized(b)
            assert ca==cb and len(sa)==len(sb)==2
            if exact:assert a==b and sa==[411,412]
            receipts.append(dict(bitexact=exact,page_duration=span,bytes=len(a),complete_equal=exact,
                                 equal_after_serial_crc_normalization=True))
    alias=tmp/"second-alias.ogg"; os.link(two,alias); before=two.read_bytes()
    refused=run([app,"-y",*args,"-bitexact","-f","ogg",alias])
    assert refused.returncode and alias.read_bytes()==two.read_bytes()==before
    remux=["-v","error","-f","ogg","-i","-","-map","0:a:1","-c:a","copy","-bitexact",
           "-serial_offset","88","-page_duration","1","-f","ogg","-"]
    assert success([app,*remux],wire)==success([stock,*remux],wire)
    return receipts


def live(app,wire,expected):
    pp=split(wire);i=next(i for i,p in enumerate(pp) if p[27+p[26]]==255)
    # First data page may belong to either stream. Publish through a complete
    # selected FLAC packet, keeping the input descriptor open throughout.
    j=next(j for j,p in enumerate(pp[i:],i) if struct.unpack_from("<I",p,14)[0]==166)
    with subprocess.Popen([app,"-v","error","-f","ogg","-i","pipe:0","-map","0:a:1","-f","s16le","pipe:1"],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,bufsize=0) as child:
        child.stdin.write(b"".join(pp[:j])+pp[j][:-1])
        assert not select.select([child.stdout],[],[],0.1)[0]
        child.stdin.write(pp[j][-1:])
        assert select.select([child.stdout],[],[],5)[0]
        first=os.read(child.stdout.fileno(),8192)
        assert first and expected.startswith(first)
        child.stdin.close()
        assert child.wait(timeout=5)==0
    return len(first)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("app","tool","stock"):p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--report",type=Path)
    p.add_argument("--sanitize",action="store_true")
    a=p.parse_args(); app,tool,stock=(f.resolve() for f in (a.app,a.tool,a.stock))
    if a.sanitize:
        for f in (app,tool):
            symbols=success(["nm",f]);assert b"__asan_init" in symbols and b"__ubsan_handle_" in symbols
    with tempfile.TemporaryDirectory(prefix="vive-ogg-cli-") as d:
        tmp=Path(d);sources,groups=make_mixed(stock,tmp)
        result={"stock":success([stock,"-version"]).decode().splitlines()[0],
                "host":f"{platform.system()} {platform.machine()}","whole_cli_asan_ubsan":a.sanitize}
        result["selection"]=check_selection(app,stock,tmp,sources,groups)
        packed=success([stock,"-v","error","-i",sources["F1"][0],"-i",sources["F2"][0],
                        "-map","0:a:0","-map","1:a:0","-c","copy","-bitexact","-serial_offset","165","-f","ogg","-"])
        result["registered_packets"]=[
            check_granules(tool,stock,tmp,groups["SO2F1"],1,2,166),
            check_granules(tool,stock,tmp,packed,0,0,165)]
        assert None in result["registered_packets"][1]["page_stamps"]
        result["mux"]=mux_checks(app,stock,tmp,sources,groups["O2F1"])
        result["bytes_before_stdin_eof"]=live(app,groups["O2F1"],sources["F1"][1])
        seen=tmp/"preserve.pcm";seen.write_bytes(b"keep")
        for m in ("0:a:0","0:a:12"):
            bad=run([app,"-y","-v","error","-f","ogg","-i","-","-map",m,"-f","s16le",seen],groups["O2F1"])
            assert bad.returncode and not bad.stdout and seen.read_bytes()==b"keep"
        for fmt in ("data","flac"):
            copy=["-v","error","-f","ogg","-i","-","-map","0:a:1","-c:a","copy","-f",fmt,"-"]
            ours,theirs=(success([exe,*copy],groups["O2F1"]) for exe in (app,stock))
            if fmt=="data":assert ours==theirs
            else:
                decode=[stock,"-v","error","-f","flac","-i","-","-f","s16le","-"]
                assert success(decode,ours)==success(decode,theirs)==sources["F1"][1]
        result["copy_targets"]=["native FLAC, PCM roundtrip","data, every compressed byte"]
        wide,_=source(stock,tmp,"wide",3,48000,1991,192,24)
        demux=success([stock,"-v","error","-i",wide,"-c","copy","-bitexact","-f","ogg","-"])
        formats=["s32le","s24le","s24be","u8"]
        for fmt in formats:
            args=["-v","error","-f","ogg","-i","-","-c:a","pcm_"+fmt,"-f",fmt,"-"]
            assert success([app,*args],demux)==success([stock,*args],demux)
        result["pcm24_outputs"]=formats
        selected=tmp/"file-output.flac"
        success([app,"-i",tmp/"SO2F1.ogg","-map","0:2","-c","copy",selected])
        assert success([stock,"-v","error","-i",selected,"-f","s16le","-"])==sources["F1"][1]
        result["rejected_output_unchanged"]=["selected Opus","missing audio map","second input hard link"]
        if a.report:a.report.write_text(json.dumps(result,indent=2)+"\n")
        print(f"{len(result['selection'])} registered choices on files/pipes; mux bytes, physical granules, and live output agree")


if __name__=="__main__":main()
