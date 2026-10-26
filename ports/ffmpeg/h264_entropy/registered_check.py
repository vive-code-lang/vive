"""Compare full stock and registered decoder runs, then prove refusal cannot fall back."""
import argparse
import ctypes as C
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from stock_check import build, dry_command, instrument, run
from generate_tables import PIN
from check import CORE, U8, U64, SIZE, SENTINEL

EVENT=struct.Struct("=21i")

def traced_registered(target,runtime,out):
    link=dry_command(target,"libavcodec/libavcodec.a","ffmpeg_g"," -o ffmpeg_g ")
    cc=link[0]; real=out/"entropy-original.o"; shim=out/"entropy-interpose.o"
    run([cc,"-std=c11","-O3","-I",runtime,"-Dvive_h264_cavlc=vive_checked_cavlc","-c",
         target.parent/"link/h264_cavlc.c","-o",real])
    run([cc,"-std=c11","-O3","-c",HERE/"interpose.c","-o",shim])
    exe=out/"ffmpeg-checked-trace"
    link[link.index("-o")+1]=str(exe)
    # Satisfy the entropy symbol with the wrapper before the real static archive;
    # the checked scatter still comes from the unmodified archive.
    at=link.index("-lavcodec")
    link[at:at]=[str(real),str(shim)]
    run(link,cwd=target)
    return exe

def references(target):
    nm=subprocess.check_output(["nm","-u",target/"libavcodec/h264_cavlc.o"],text=True)
    return sorted(s for s in {line.split()[-1].lstrip("_") for line in nm.splitlines() if line.split()} if s.startswith("vive_"))

def scatter_checks(target,runtime,out,cc):
    so=out/"scatter.so"
    run([cc,"-std=c11","-O2","-shared","-fPIC","-I",runtime,target.parent/"link/h264_cavlc_apply.c","-o",so])
    fn=C.CDLL(str(so)).vive_h264_cavlc_apply; fn.restype=C.c_bool
    fn.argtypes=[C.POINTER(U8),SIZE]*4+[U64,U64,U64,C.POINTER(U64)]
    def raw_array(b):
        return (U8*len(b)).from_buffer_copy(b)
    def trial(levels,scan,factors,dst,wide,big,expected):
        raw=struct.pack("<17i",sum(v!=0 for v in levels),*(levels+[0]*(16-len(levels))))
        buf=raw_array(dst); outword=U64(SENTINEL)
        yes=fn(raw_array(raw),len(raw),raw_array(scan),len(scan),raw_array(factors),len(factors),buf,len(dst),
               len(levels),wide,big,C.byref(outword))
        if expected is None:
            assert not yes and outword.value==SENTINEL and bytes(buf)==dst
        else:
            assert yes and outword.value==sum(v!=0 for v in levels) and bytes(buf)==expected
    count=0
    for big,wide in [(b,w) for b in (0,1) for w in (0,1)]:
        size=2<<wide; order="big" if big else "little"
        levels=[-5,0,0x10001,0]; scan=bytes([5,2,1,4]); original=b"\xb5"*(8*size)
        for quant in (None, [1,0xffffffff,3,4,5,0x80000002,7,8]):
            decoded=bytearray(original)
            for level,index in zip(levels,scan):
                if not level: continue
                if quant:
                    x=(level*quant[index]+32)&0xffffffff
                    level=(x-(1<<32) if x>=1<<31 else x)>>6
                decoded[index*size:(index+1)*size]=(level%(1<<(8*size))).to_bytes(size,order)
            factors=b"" if quant is None else b"".join(q.to_bytes(4,order) for q in quant)
            trial(levels,scan,factors,original,wide,big,decoded); count+=1
            trial(levels,bytes([5,2,8,4]),factors,original,wide,big,None); count+=1
        trial([0]*4,b"",b"",b"",wide,big,b""); count+=1
    return count

def decode(exe,stream,env=None):
    args=["-hide_banner","-loglevel","error","-xerror","-err_detect","explode","-threads","1","-f","h264",
          "-i",str(stream),"-map","0:v:0","-threads","1","-f","rawvideo","pipe:1"]
    return subprocess.run([exe,*args],capture_output=True,env=env)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock-build",type=Path,required=True)
    cli.add_argument("--registered-build",type=Path,required=True)
    cli.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    cli.add_argument("--runtime",type=Path,default=CORE/"runtime")
    cli.add_argument("--out",type=Path,required=True)
    cli.add_argument("--ffprobe",type=Path,help="optional pinned FFprobe for picture metadata")
    cli.add_argument("--stream",type=Path,action="append",help="override default checked fixtures")
    cli.add_argument("--idct-evidence",type=Path,help="also test all streams from h264_idct_blocks_check.py --evidence")
    cli.add_argument("--cc",default="cc")
    args=cli.parse_args(); out=args.out.resolve(); out.mkdir(parents=True,exist_ok=True)
    stock=args.stock_build.resolve(); target=args.registered_build.resolve(); runtime=args.runtime.resolve()
    stock_symbols,hybrid_symbols=references(stock),references(target)
    assert stock_symbols==[] and hybrid_symbols==["vive_h264_cavlc","vive_h264_cavlc_apply"],(stock_symbols,hybrid_symbols)
    assert "#define CONFIG_LIBVIVE_H264_CAVLC 1" in (target/"config.h").read_text()
    build(args.native.resolve(),runtime,out,args.cc)
    observed,_,version=instrument(stock,out,runtime); traced=traced_registered(target,runtime,out)
    report={"ffmpeg_revision":PIN,"ffmpeg":version,"registered_object_imports":hybrid_symbols,
            "scatter_cases":scatter_checks(target,runtime,out,args.cc),"streams":[]}
    default=[HERE.parent/"results/h264-idct/streams/baseline.h264", HERE/"fixtures/yuv422p10le-field.h264"]
    streams=list(args.stream or default)
    if args.idct_evidence:
        seen={s.name for s in streams}
        streams.extend(s for s in sorted(args.idct_evidence.glob("*.h264")) if s.name not in seen)
    for i,stream in enumerate(streams):
        stream=stream.resolve(); trace=[out/f"{i}-{name}.events" for name in ("stock","checked")]; counts=out/f"{i}-stock.json"
        for path in [*trace,counts]:
            path.unlink(missing_ok=True)
        stock_frames=decode(stock/"ffmpeg",stream); stock_frames.check_returncode()
        hybrid_frames=decode(target/"ffmpeg",stream); hybrid_frames.check_returncode()
        assert stock_frames.stdout and hybrid_frames.stdout==stock_frames.stdout, f"registered pixels differ: {stream}"
        for exe,event in [(observed,trace[0]),(traced,trace[1])]:
            p=decode(exe,stream,{**os.environ,"VIVE_CAVLC_EVENTS":str(event),"VIVE_CAVLC_COUNTS":str(counts)})
            if p.returncode: raise ValueError(f"{exe.name}: {p.stderr.decode()}")
            assert p.stdout==stock_frames.stdout,f"traced pixels differ: {stream}"
        # CABAC inputs are valid control streams and never call either CAVLC implementation.
        a,b=[p.read_bytes() if p.is_file() else b"" for p in trace]
        assert len(a)%EVENT.size==0
        if a!=b:
            pairs=list(zip(EVENT.iter_unpack(a),EVENT.iter_unpack(b)))
            first=next((i for i,(x,y) in enumerate(pairs) if x!=y),len(pairs))
            raise ValueError(f"predictor/cursor/coefficient mismatch in {stream} at event {first}")
        n=len(a)//EVENT.size
        detail=json.loads(counts.read_text()) if n else {"blocks":0}
        assert n==detail["blocks"]
        if stream in default and not detail.get("nonempty"): raise ValueError(f"missing CAVLC coverage for {stream}")
        if stream.name=="yuv422p10le-field.h264" and not detail["context_counts"][5]:
            raise ValueError("fixture did not call 4:2:2 chroma DC")
        metadata={}
        if args.ffprobe:
            response=subprocess.check_output([args.ffprobe.resolve(),"-v","error","-select_streams","v:0","-count_frames",
                    "-show_entries","stream=pix_fmt,field_order,profile,width,height,nb_read_frames","-of","json",stream])
            metadata=json.loads(response)["streams"][0]
            if stream.name=="yuv422p10le-field.h264" and not (
                    metadata["pix_fmt"]=="yuv422p10le" and metadata["field_order"] in ("tt","tb","bt","bb")):
                raise ValueError(f"expected interlaced 10-bit 4:2:2: {metadata}")
        report["streams"].append({"input":stream.name,"metadata":metadata,"identical_decoded_bytes":len(stock_frames.stdout),
                                  "identical_context_cursor_and_coefficient_events":n,**detail})
    # The demuxer may decode the first picture speculatively to discover
    # stream parameters. Refuse a block after that probe, during the requested
    # transcode, and compare the complete output with the non-injected run.
    denial_stream=default[0]
    reference=decode(stock/"ffmpeg",denial_stream)
    reference.check_returncode()
    p=decode(traced,denial_stream,{**os.environ,"VIVE_CAVLC_DENY_AT":"60000"})
    if not (p.stderr.count(b"injected CAVLC refusal at call 60000")==1 and
            b"checked H.264 CAVLC block rejected" in p.stderr and p.stdout!=reference.stdout):
        raise AssertionError(f"refusal did not affect the actual decode: return={p.returncode}, bytes={len(p.stdout)}, stderr={p.stderr[:600]}")
    report["forced_residual"]={"input":denial_stream.name,"one_based_call":60000,"injected_refusals":1,
                               "ffmpeg_exit":p.returncode,"emitted_bytes":len(p.stdout),"stock_bytes":len(reference.stdout)}
    if len(p.stdout)==len(reference.stdout):
        report["forced_residual"]["different_output_bytes"]=sum(a!=b for a,b in zip(p.stdout,reference.stdout))
    (out/"registered-report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__": main()
