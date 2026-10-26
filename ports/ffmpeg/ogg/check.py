"""Build the checked Ogg FLAC file/pipe adapter and compare real registered codecs."""

import argparse
import ctypes
import json
import os
import platform
import random
import select
import struct
import subprocess
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
MODULES = run_path(str(HERE/"modules.py"))["MODULES"]
PORT = HERE.parent
ROOT = PORT.parents[1]
NONE = 2**64-1
PAGE = 27+255+255*255
EXPORTS = {
    **{HERE/(name+".vive"):" ".join(entries) for name,entries in MODULES.items()},
    PORT/"flac.vive": "flac_frame",
    PORT/"flac_stream.vive": "flac_stream_start flac_stream_packet",
}
EXPORTS[HERE/"page.vive"] += " ogg_page_need ogg_page_info"


def run(argv, data=None):
    if data is None:
        return subprocess.run(argv, stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    # The producer can fill stdin while the decoder fills stdout. Drain both
    # real OS pipes concurrently, including on macOS with small pipe buffers.
    with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
        sink=child.stdin
        child.stdin=None
        def feed():
            try:
                with sink:sink.write(data)
            except BrokenPipeError:
                pass
        writer=threading.Thread(target=feed)
        writer.start()
        try:
            stdout,stderr=child.communicate(timeout=120)
        except subprocess.TimeoutExpired:
            child.kill()
            child.communicate()
            raise
        finally:
            writer.join()
        return subprocess.CompletedProcess(argv,child.returncode,stdout,stderr)


def success(argv, data=None):
    r=run(argv,data)
    if r.returncode:
        raise RuntimeError(f"{argv} exited {r.returncode}: {r.stderr.decode(errors='replace')}")
    return r.stdout


def build(native, out, cc="cc", sanitize=False):
    out.mkdir(parents=True,exist_ok=True)
    flags=[cc,"-std=c11","-O2","-fPIC","-I",ROOT/"core/runtime"]
    if sanitize: flags+=["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"]
    def compile_one(job):
        module,name=job
        source,obj=out/(name+".c"),out/(name+".o")
        source.write_bytes(success([native,"export",module,name,"vive_"+name]))
        success([*flags,"-c",source,"-o",obj])
        return obj
    with ThreadPoolExecutor(4) as pool:
        objects=list(pool.map(compile_one,[(m,n) for m,entries in EXPORTS.items() for n in entries.split()]))
    tool=out/"ogg-flac"
    success([*flags,HERE/"stream.c",HERE/"tool.c",*objects,"-o",tool])
    if not sanitize:
        success([*flags,"-shared",*objects,"-o",out/"ogg.so"])
    return tool


def crc(data):
    value=0
    for b in data:
        value ^= b<<24
        for _ in range(8):
            value=((value<<1) ^ (0x04c11db7 if value&(1<<31) else 0))&0xffffffff
    return value


def page(serial,seq,flags,gp,laces,body):
    assert sum(laces)==len(body) and len(laces)<=255
    b=bytearray(b"OggS"+bytes((0,flags))+struct.pack("<QIII",gp,serial,seq,0)+bytes([len(laces)])+bytes(laces)+body)
    struct.pack_into("<I",b,22,crc(b))
    return bytes(b)


def split(wire):
    result=[]
    while wire:
        assert wire[:4]==b"OggS" and len(wire)>=27
        n=wire[26]
        length=27+n+sum(wire[27:27+n])
        assert len(wire)>=length
        result.append(wire[:length])
        wire=wire[length:]
    return result


def mutate(p,offset,fmt,value):
    p=bytearray(p)
    struct.pack_into(fmt,p,offset,value)
    struct.pack_into("<I",p,22,0)
    struct.pack_into("<I",p,22,crc(p))
    return bytes(p)


def checked_page(library):
    lib=ctypes.CDLL(str(library))
    w=ctypes.c_uint64
    p,z,o=ctypes.c_void_p,ctypes.c_size_t,ctypes.POINTER(w)
    def fn(name,args):
        f=getattr(lib,"vive_"+name);f.argtypes=args;f.restype=ctypes.c_bool
        return f
    mux=fn("ogg_mux_page",[p,z,p,z]+[w]*6+[o]*4)
    need=fn("ogg_page_need",[p,z,o,o])
    info=fn("ogg_page_info",[p,z,w]+[o]*7)
    piece=fn("ogg_piece",[p,z]+[w]*4+[o]*4)
    stream=fn("ogg_stream_page",[w]*6+[o]*3)
    lengths=[0,1,254,255,256,64770,65024,65025,65026,130050,131071]
    for n in lengths:
        data=random.Random(n).randbytes(n);pos=0;seq=0xffffffff;wire=[]
        while True:
            before=pos
            out=ctypes.create_string_buffer(PAGE)
            vals=[w(777) for _ in range(4)]
            assert mux(data,n,out,PAGE,pos,621,seq,1,1,988,*map(ctypes.byref,vals))
            pos,done,seq,used=(v.value for v in vals)
            remaining=n-before;segments=min(255,remaining//255+1)
            complete=remaining<65025
            laces=[255]*(segments-1)+([remaining%255] if complete else [255])
            expected=page(621,(seq-1)&0xffffffff,(2 if before==0 else 1)|(4 if complete else 0),
                          988 if complete else NONE,laces,data[before:pos])
            assert out.raw[:used]==expected and done==complete
            for available in (0,26,27,27+segments-1,used-1,used):
                a,b=w(44),w(55)
                assert need(expected,available,ctypes.byref(a),ctypes.byref(b))
                assert (b.value==used if available==used else b.value==0 and a.value>available)
            vals=[w(900) for _ in range(7)]
            assert info(expected,used,1,*map(ctypes.byref,vals))
            wire.append(expected)
            if done:break
        assert sum(len(q)-27-q[26] for q in wire)==n
    data=b"test"+bytes(510)
    packed=page(2,0,0,567,[4,255,0,255],data)
    idx,pos=0,31
    for count,ended,stamp in [(4,1,NONE),(255,1,567),(255,0,NONE)]:
        vals=[w(555) for _ in range(4)]
        assert piece(packed,len(packed),idx,pos,3,567,*map(ctypes.byref,vals))
        idx,used,complete,gp=(v.value for v in vals)
        assert (used,complete,gp)==(count,ended,stamp)
        pos+=used
    canary=ctypes.create_string_buffer(bytes([42])*40,40); vals=[w(777) for _ in range(4)]
    assert not mux(b"abc",3,canary,30,0,8,0,1,1,1,*map(ctypes.byref,vals))
    assert canary.raw==bytes([42])*40 and all(v.value==777 for v in vals)
    bad=bytearray(packed);bad[-1]^=1
    vals=[w(999) for _ in range(7)]
    assert not info(bytes(bad),len(bad),0,*map(ctypes.byref,vals)) and all(v.value==999 for v in vals)
    for prior,seq in [(0xffffffff,0xffffffff),(0,0)]:
        a,b,c=w(),w(),w()
        assert stream(1,prior,0,0,0,seq,ctypes.byref(a),ctypes.byref(b),ctypes.byref(c))
        assert a.value==(seq+1)&0xffffffff
    return {"packet_lengths":lengths,"continued_terminator":True,"multi_packet_granules":[None,567,None],
            "untouched_refusals":2,"sequence_wrap":True}


def probe(stock,source,wire,track):
    data=success([stock.with_name("ffprobe"),"-v","error","-select_streams",f"a:{track}","-show_packets",
                   "-show_entries","packet=pts,duration,size","-of","json",source],wire if source=="-" else None)
    return [(int(p["pts"]),int(p["duration"]),int(p["size"])) for p in json.loads(data)["packets"]]


def command(tool,mode,source,track=0,strict=True,data=None):
    return run([tool,mode,source,"-",str(track),"strict" if strict else "default"],data)


def rows(r):
    assert r.returncode==0,r.stderr
    return [tuple(map(int,line.split())) for line in r.stdout.splitlines()]


def decode_stock(stock,source,data,track=0,fmt="s16le"):
    return run([stock,"-v","error","-f","ogg","-i",source,"-map",f"0:a:{track}","-f",fmt,"-"],data if source=="-" else None)


def source(stock,tmp,label,ch,rate,frames,block,bits=16):
    raw=random.Random(frames*ch).randbytes(ch*frames*(bits//8))
    native=tmp/(label+".flac")
    success([stock,"-y","-v","error","-f",f"s{bits}le","-ac",str(ch),"-ar",str(rate),"-i","-",
             "-c:a","flac","-frame_size",str(block),"-bitexact","-f","flac",native],raw)
    canonical=raw if bits==16 else b"".join(b"\0"+raw[i:i+3] for i in range(0,len(raw),3))
    return native,canonical


def compare(tool,stock,wire,expected,track,tmp,label,stock_track=None,fmt="s16le"):
    path=tmp/(label+".ogg");path.write_bytes(wire)
    observed=[]
    for source in [path,"-"]:
        via=wire if source=="-" else None
        ref=decode_stock(stock,source,wire,track if stock_track is None else stock_track,fmt)
        assert ref.returncode==0 and ref.stdout==expected,(label,track,ref.stderr)
        for strict in [True,False]:
            got=command(tool,"decode",source,track,strict,via)
            assert got.returncode==0 and got.stdout==expected,(label,source,track,strict,got.returncode,got.stderr,len(got.stdout),len(expected))
            native=command(tool,"demux",source,track,strict,via)
            assert native.returncode==0 and native.stdout.startswith(b"fLaC")
            decoded=success([stock,"-v","error","-f","flac","-i","-","-f",fmt,"-"],native.stdout)
            assert decoded==expected
        trace=rows(command(tool,"packets",source,track,True,via))
        theirs=probe(stock,source,wire,track if stock_track is None else stock_track)
        assert [(pts,duration,size) for _,pts,duration,_,size in trace]==theirs,(label,trace,theirs)
        observed.append(dict(case=label,transport="pipe" if source=="-" else "file",packets=len(trace),
                             samples=trace[-1][1]+trace[-1][2],serial=trace[0][0]))
    return observed


def malformed(tool,stock,wire):
    pp=split(wire); assert len(pp)>=7
    chosen=3
    damaged=bytearray(pp[chosen]);damaged[22]^=1
    bad_frame=mutate(pp[chosen],len(pp[chosen])-1,"B",pp[chosen][-1]^1)
    bad_comment=mutate(pp[1],27+pp[1][26]+4,"<I",0xffffffff)
    variants={"bad_page_crc":pp[:chosen]+[bytes(damaged)]+pp[chosen+1:],
              "valid_page_bad_flac_footer":pp[:chosen]+[bad_frame]+pp[chosen+1:],
              "truncated_comment_vendor":[pp[0],bad_comment]+pp[2:],
              "sequence_gap":pp[:chosen]+[mutate(pp[chosen],18,"<I",712)]+pp[chosen+1:],
              "wrong_granule":pp[:chosen]+[mutate(pp[chosen],6,"<Q",88)]+pp[chosen+1:],
              "missing_eos":pp[:-1]+[mutate(pp[-1],5,"B",pp[-1][5]&~4)],
              "foreign_prefix":[b"junk"+pp[0]]+pp[1:],
              "truncated_tail":pp[:-1]+[pp[-1][:-6]]}
    observed=[]
    for label,parts in variants.items():
        data=b"".join(parts)
        ref=decode_stock(stock,"-",data)
        strict=command(tool,"decode","-",strict=True,data=data)
        default=command(tool,"decode","-",strict=False,data=data)
        assert strict.returncode!=0,label
        assert (default.returncode==0)==(ref.returncode==0) and default.stdout==ref.stdout,(label,ref.stderr,default.stderr,len(ref.stdout),len(default.stdout))
        if label=="valid_page_bad_flac_footer":
            copied=command(tool,"demux","-",strict=False,data=data)
            damaged_frame=bad_frame[27+bad_frame[26]:]
            assert copied.returncode==0 and damaged_frame in copied.stdout
        observed.append({"case":label,"stored_stock_bytes":len(ref.stdout),"strict_partial_bytes":len(strict.stdout)})
    return observed


def sync_limit(tool,stock,wire,tmp):
    out=[]
    pages=split(wire)
    for n,at in ((65306,0),(65307,0),(65307,2),(65307,3)):
        data=b"".join(pages[:at])+b"x"*n+b"".join(pages[at:])
        path=tmp/"leading.ogg";path.write_bytes(data)
        for source in (path,"-"):
            given=data if source=="-" else None
            ref=decode_stock(stock,source,data)
            got=command(tool,"decode",source,strict=False,data=given)
            assert (got.returncode==0)==(ref.returncode==0)==(n==65306 or at==3) and got.stdout==ref.stdout
            out.append({"junk_bytes":n,"after_pages":at,"transport":"pipe" if source=="-" else "file",
                        "pcm_bytes":len(got.stdout),"stock_success":not ref.returncode})
    return out


def orphan(tool,stock,wire):
    pages=split(wire)
    i=next(i for i,p in enumerate(pages) if p[5]&1)
    assert i>=3 and not pages[i-1][5]&1
    data=b"".join(pages[:i-1]+pages[i:])
    ref=decode_stock(stock,"-",data)
    default=command(tool,"decode","-",strict=False,data=data)
    assert ref.returncode==default.returncode==0 and default.stdout==ref.stdout and ref.stdout
    strict=command(tool,"decode","-",strict=True,data=data)
    assert strict.returncode!=0 and not strict.stdout
    lost_flag=b"".join(pages[:i]+[mutate(pages[i],5,"B",pages[i][5]&~1)]+pages[i+1:])
    restored=command(tool,"decode","-",strict=False,data=lost_flag)
    stock_flag=decode_stock(stock,"-",lost_flag)
    assert restored.returncode==stock_flag.returncode==0 and restored.stdout==stock_flag.stdout
    assert command(tool,"decode","-",strict=True,data=lost_flag).returncode!=0
    return {"lost_page_sequence":struct.unpack_from("<I",pages[i-1],18)[0],
            "recovered_pcm_bytes":len(default.stdout),"strict_bytes":len(strict.stdout),
            "missing_cont_flag_stock_pcm_bytes":len(restored.stdout)}


def multiplexed(tool,stock,sources,tmp):
    first,second=(pair[0] for pair in sources[:2])
    cmd=[tool,"mux2",first,second,"-","411"]
    wire=success(cmd)
    stock_wire=success([stock,"-v","error","-f","flac","-i",first,"-f","flac","-i",second,
                        "-map","0:a","-map","1:a","-c","copy","-bitexact","-serial_offset","411","-f","ogg","-"])
    assert wire==stock_wire
    assert success([tool,"mux2","-",second,"-","411"],first.read_bytes())==wire
    assert success([tool,"mux2",first,"-","-","411"],second.read_bytes())==wire
    too_many=run([tool,"mux2",first,second,"-","4294967295"])
    assert too_many.returncode and not too_many.stdout
    pp=split(wire)
    assert [p[5] for p in pp[:2]]==[2,2]
    assert [struct.unpack_from("<I",p,14)[0] for p in pp[:2]]==[411,412]
    points=[]
    for p in pp[4:]:
        gp,sid=struct.unpack_from("<QI",p,6)
        if gp!=NONE:points.append(Fraction(gp,8000 if sid==411 else 44100))
    assert points==sorted(points)
    records=[]
    for i,(_,expected) in enumerate(sources[:2]):
        records+=compare(tool,stock,wire,expected,i,tmp,f"vive-multi-{i}")
    return records,{"streams":2,"identical_bytes":len(wire),"pages":len(pp)}


def mixed_opus(tool,stock,sources,tmp):
    opus=tmp/"unselected.opus"
    success([stock,"-y","-v","error","-f","s16le","-ar","48000","-ac","2","-i","-",
             "-c:a","opus","-strict","experimental","-bitexact","-f","opus",opus],bytes(4800*4))
    native,expected=sources[0]
    wire=success([stock,"-v","error","-i",opus,"-f","flac","-i",native,"-map","0:a","-map",
                  "1:a","-c","copy","-bitexact","-serial_offset","70","-f","ogg","-"])
    return compare(tool,stock,wire,expected,0,tmp,"selected-flac-among-opus",stock_track=1)


def empty_stream(tool,stock,tmp):
    native,_=source(stock,tmp,"empty",1,8000,0,192)
    wire=success([stock,"-v","error","-f","flac","-i",native,"-c","copy","-bitexact",
                  "-serial_offset","431","-f","ogg","-"])
    ours=command(tool,"mux",native,431)
    assert ours.returncode==0 and ours.stdout==wire
    pp=split(wire)
    assert len(pp)==2 and not pp[-1][5]&4
    finished=pp[0]+mutate(pp[1],5,"B",4)
    for data in (wire,finished):
        path=tmp/"empty.ogg";path.write_bytes(data)
        for source_name in [path,"-"]:
            ref=decode_stock(stock,source_name,data)
            got=command(tool,"decode",source_name,strict=False,data=data if source_name=="-" else None)
            assert ref.returncode and got.returncode and not ref.stdout and not got.stdout
    assert command(tool,"decode","-",strict=True,data=wire).returncode
    assert command(tool,"decode","-",strict=True,data=finished).returncode==0
    return {"identical_mux_bytes":len(wire),"stock_headers_only_refused":True,"strict_empty_with_eos":True}


def chained(tool,stock,sources,tmp):
    native,first=sources[0]
    other,second=source(stock,tmp,"replacement",1,8000,1703,192)
    links=[command(tool,"mux",path,267+i).stdout for i,path in enumerate((native,other))]
    observed=[]
    for missing_eos in (False,True):
        pp=split(links[0])
        if missing_eos:pp[-1]=mutate(pp[-1],5,"B",pp[-1][5]&~4)
        wire=b"".join(pp)+links[1]
        file=tmp/"chain.ogg";file.write_bytes(wire)
        for source_name in (file,"-"):
            stdin=wire if source_name=="-" else None
            ref=decode_stock(stock,source_name,wire)
            got=command(tool,"decode",source_name,0,False,stdin)
            assert ref.returncode==got.returncode==0 and got.stdout==ref.stdout==first+second
            trace=rows(command(tool,"packets",source_name,0,False,stdin))
            assert [(p,d,l) for _,p,d,_,l in trace]==probe(stock,source_name,wire,0)
            native_chain=command(tool,"demux",source_name,0,False,stdin)
            assert native_chain.returncode==0 and native_chain.stdout.count(b"fLaC")==1
            assert success([stock,"-v","error","-f","flac","-i","-","-f","s16le","-"],
                           native_chain.stdout)==first+second
            assert command(tool,"decode",source_name,1,False,stdin).returncode
            if not missing_eos:
                assert command(tool,"decode",source_name,0,True,stdin).stdout==first
                assert command(tool,"decode",source_name,1,True,stdin).stdout==second
            observed.append({"missing_first_eos":missing_eos,"transport":"pipe" if source_name=="-" else "file",
                             "packets":len(trace),"pcm_bytes":len(got.stdout)})
    return observed


def comments(tool,stock,sources,tmp):
    native,_=sources[0]
    line=success([stock.with_name("ffprobe"),"-v","error","-show_entries","packet=pos",
                  "-of","csv=p=0",native]).splitlines()[0]
    original=native.read_bytes()
    vendor=b"foreign encoder"
    tags=[b"title=Ogg Flac",b"CUSTOM=keep=value",b"waveformatextensible_channel_mask=0x4"]
    note=struct.pack("<I",len(vendor))+vendor+struct.pack("<I",len(tags))
    note+=b"".join(struct.pack("<I",len(item))+item for item in tags)
    stream=bytearray(original[:42]);stream[4]=0
    altered=tmp/"comments.flac"
    altered.write_bytes(stream+b"\x84"+len(note).to_bytes(3,"big")+note+original[int(line):])
    ours=command(tool,"mux",altered,177)
    other=success([stock,"-v","error","-f","flac","-i",altered,"-c","copy","-bitexact",
                   "-serial_offset","177","-f","ogg","-"])
    assert ours.returncode==0 and ours.stdout==other and tags[0] in other and tags[1] in other
    assert vendor not in other and tags[2] not in other
    return {"identical_bytes":len(other),"retained_user_tags":2,"speaker_mask_moved_to_layout":True}


def live(tool,wire,expected):
    pp=split(wire)
    with subprocess.Popen([tool,"decode","-","-","0","strict"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,bufsize=0) as p:
        p.stdin.write(b"".join(pp[:2])+pp[2][:-1])
        assert not select.select([p.stdout],[],[],.12)[0]
        p.stdin.write(pp[2][-1:])
        assert select.select([p.stdout],[],[],5)[0]
        data=os.read(p.stdout.fileno(),8192)
        assert data and expected.startswith(data)
        p.stdin.close()
        assert p.wait(timeout=5)!=0   # deliberately omit the final EOS page
    return {"bytes_before_eof":len(data),"incomplete_page_unpublished":True,"missing_eos_refused":True}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c",required=True,type=Path)
    p.add_argument("--stock",required=True,type=Path)
    p.add_argument("--out",type=Path)
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--compiler-revision",help="source revision of the supplied nativeC tool")
    p.add_argument("--stock-revision",help="source revision of the supplied FFmpeg tool")
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    a=p.parse_args();stock=a.stock.resolve()
    banner=success([stock,"-version"]).decode().splitlines()[0]
    assert banner.startswith("ffmpeg version 8.1.1 "),banner
    with tempfile.TemporaryDirectory(prefix="vive-ogg-") as d:
        tmp=Path(d);out=a.out.resolve() if a.out else tmp/"build"
        tool=build(a.native_c.resolve(),out,a.cc,a.sanitize)
        result={"host":f"{platform.system()} {platform.machine()}","stock":banner,"asan_ubsan":a.sanitize,
                "cc":success([a.cc,"--version"]).decode().splitlines()[0]}
        if a.compiler_revision:result["compiler_revision"]=a.compiler_revision
        if a.stock_revision:result["stock_revision"]=a.stock_revision
        if a.sanitize:
            symbols=success(["nm",tool])
            assert b"__asan_init" in symbols and b"__ubsan_handle_" in symbols
        if not a.sanitize:result["direct"]=checked_page(out/"ogg.so")
        specs=[("mono",1,8000,12355,192,16),("stereo",2,44100,90251,1152,16),
               ("eight",8,48000,16513,8192,16),("wide",3,48000,4201,576,24)]
        sources=[source(stock,tmp,*spec) for spec in specs]
        result["inputs"]=[dict(zip(("name","channels","rate","frames","block","bits"),spec)) for spec in specs]
        records=[];selected_wire=None
        result["mux_bytes"]=[]
        for i,(native,expected) in enumerate(sources):
            fmt="s16le" if specs[i][-1]<=16 else "s32le"
            stock_wire=success([stock,"-v","error","-f","flac","-i",native,"-c:a","copy","-bitexact",
                                "-serial_offset",str(17+i),"-f","ogg","-"])
            records+=compare(tool,stock,stock_wire,expected,0,tmp,f"stock-{i}",fmt=fmt)
            ours=command(tool,"mux",native,i+31)
            assert ours.returncode==0,(i,ours.stderr)
            pipe=command(tool,"mux","-",i+31,data=native.read_bytes())
            assert pipe.returncode==0 and pipe.stdout==ours.stdout
            records+=compare(tool,stock,ours.stdout,expected,0,tmp,f"vive-{i}",fmt=fmt)
            for mode,span in (("mux",1000000),("mux1",1),("mux0",0)):
                emitted=ours.stdout if mode=="mux" else command(tool,mode,native,i+31).stdout
                control=success([stock,"-v","error","-f","flac","-i",native,"-c:a","copy","-bitexact",
                                 "-page_duration",str(span),"-serial_offset",str(i+31),"-f","ogg","-"])
                assert emitted==control,(i,span,[len(p) for p in split(emitted)],[len(p) for p in split(control)])
                result["mux_bytes"].append({"input":i,"duration_us":span,"identical_bytes":len(emitted),
                                            "pages":len(split(emitted))})
                if i==0 and mode=="mux1":selected_wire=emitted
            if i==2:
                assert any(x[5]&1 for x in split(ours.stdout))
                result["orphaned_continuation"]=orphan(tool,stock,ours.stdout)
        args=[stock,"-y","-v","error"]
        for file,_ in sources[:2]:args+=["-f","flac","-i",file]
        multi=success([*args,"-map","0:a","-map","1:a","-c","copy","-bitexact","-serial_offset","14","-f","ogg","-"])
        for index,(_,expected) in enumerate(sources[:2]):
            records+=compare(tool,stock,multi,expected,index,tmp,f"multi-{index}")
        compared,result["multiplexed_bytes"]=multiplexed(tool,stock,sources,tmp)
        records+=compared
        records+=mixed_opus(tool,stock,sources,tmp)
        assert command(tool,"decode","-",2,data=multi).returncode!=0
        result["file_pipe_tracks"]=records
        result["malformed"]=malformed(tool,stock,selected_wire)
        result["resync_limit"]=sync_limit(tool,stock,selected_wire,tmp)
        result["live"]=live(tool,selected_wire,sources[0][1])
        result["empty_stream"]=empty_stream(tool,stock,tmp)
        result["chained"]=chained(tool,stock,sources,tmp)
        result["comments"]=comments(tool,stock,sources,tmp)
    if a.report:a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(records)} selected file/pipe traces and decoded PCM match stock, {len(result['malformed'])} malformed policies, live whole-page release passed")


if __name__=="__main__":
    main()
