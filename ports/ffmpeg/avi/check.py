"""Exercise real registered AVI mux/demux, packet copy, clocks, seeks and streaming."""
import argparse
import io
import json
import os
from pathlib import Path
import platform
import select
import shlex
import signal
import struct
import subprocess
import time
from threading import Thread

HERE=Path(__file__).resolve().parent
PIN="239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
PACKET="packet=stream_index,pts,dts,duration,size,pos,flags"
FIELDS="stream=index,codec_name,time_base,width,height,channels,sample_rate,bits_per_sample,extradata_size"


def run(args,data=None,status=0,timeout=30):
    # Python's single-threaded communicate() can block in a writable Darwin
    # pipe while the child is flushing its other pipe. Feed stdin independently.
    with subprocess.Popen(args,stdin=subprocess.PIPE if data is not None else subprocess.DEVNULL,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
        writer=None
        if data is not None:
            pipe=p.stdin
            p.stdin=None
            def feed():
                try:
                    with pipe:pipe.write(data)
                except BrokenPipeError:
                    pass
            writer=Thread(target=feed);writer.start()
        try:
            out,err=p.communicate(timeout=timeout)
        finally:
            if p.poll() is None:p.kill();p.wait()
            if writer:writer.join()
        assert p.returncode==status,(list(map(str,args)),p.returncode,err.decode(errors="replace")[-1600:])
        assert b"Sanitizer:" not in err and b"runtime error:" not in err,err[-2000:]
        return out


def probe(app,path,data=None,mode="--probe"):
    return json.loads(run([app,mode,path],data))


def stock_probe(stock,path,data=None,raw=False):
    found=json.loads(run([stock/"ffprobe","-v","error",*(["-fflags","+nofillin"] if raw else []),"-f","avi","-show_entries",PACKET+":"+FIELDS,
                          "-of","json",path],data))
    for s in found["streams"]:
        s.pop("disposition",None);s.pop("tags",None);s.pop("side_data_list",None)
    return found


def match_probe(stock,app,path,data=None):
    a=probe(app,path,data);b=stock_probe(stock,path,data)
    assert a["packets"]==b["packets"],(path,"packet",a["packets"][:4],b["packets"][:4])
    assert a["streams"]==b["streams"],(path,"stream",a["streams"],b["streams"])
    if not isinstance(path,Path) or path.stat().st_size < 1<<30:
        raw=probe(app,path,data,mode="--probe-raw")
        original=stock_probe(stock,path,data,raw=True)
        assert raw["packets"]==original["packets"] and all("pts" not in p and "duration" not in p for p in raw["packets"])
    return a


def copy(exe,src,dst,fmt="avi",track="0",segment=None):
    return [exe,"-v","error","-y","-f","avi","-i",src,"-map",track,"-c","copy",
            *([] if segment is None else ["-avi_segment_bytes",str(segment)]),"-f",fmt,dst]


def compile_oracle(stock,work):
    # Use the installed config of the measured stock build for its system libraries.
    config={}
    for line in (stock/"ffbuild/config.mak").read_text().splitlines():
        if "=" in line:
            key,value=line.split("=",1)
            config[key]=value.strip()
    names=["avformat","avcodec","swresample","avutil"]
    libs=[stock/("lib"+n)/("lib"+n+".a") for n in names]
    flags=[word for name in names for word in shlex.split(config["EXTRALIBS-"+name])]
    exe=work/"stock-avi-oracle"
    run([os.environ.get("CC","cc"),"-O2","-std=c11","-I",stock,"-I",stock/"src",HERE/"stock_oracle.c",*libs,*flags,"-o",exe])
    return exe


def media(stock,work,name,codec,pix="yuv420p",rate="7",level=3,audio="pcm_s16le",hz=8000,ch=1,reverse=False):
    path=work/(name+".avi")
    args=[stock/"ffmpeg","-v","error","-y"]
    if codec:args+=["-f","lavfi","-i",f"testsrc2=size=64x48:rate={rate}"]
    if audio:args+=["-f","lavfi","-i",f"sine=frequency=437:sample_rate={hz}"]
    order=(["1:a:0","0:v:0"] if reverse else ["0:v:0","1:a:0"]) if codec and audio else ["0:0"]
    for spec in order:args+=["-map",spec]
    if codec:
        args+=["-c:v",codec,"-threads:v","1","-pix_fmt",pix]
        if codec=="ffv1":args+=["-level",str(level),"-g","3"]
    if codec:args+=["-metadata:s:v:0","title=Pictures"]
    if audio:args+=["-c:a",audio,"-ac",str(ch),"-metadata:s:a:0","title=Sound"]
    args+=["-t","1.6","-metadata","title=Odd AVI","-f","avi",path]
    run(args)
    return path


def decoded(ff,path,video):
    return run([ff,"-v","error","-xerror","-i",path,"-map","0:v:0" if video else "0:a:0",
                *(["-fps_mode","passthrough","-pix_fmt","yuv420p","-threads:v","1","-c:v","rawvideo","-f","rawvideo"]
                  if video else ["-c:a","pcm_s32le","-f","s32le"]),"pipe:1"])


def qualify(stock,app,cli,work):
    cases={}
    for name,options in [
        ("ffv1v3-pcm16",dict(codec="ffv1")),
        ("pcm24-ffv1v3",dict(codec="ffv1",rate="30000/1001",audio="pcm_s24le",hz=48000,ch=2,reverse=True)),
        ("ffv1v1-pcm8",dict(codec="ffv1",rate="13",level=1,audio="pcm_u8",hz=11025)),
        ("ffv1-only",dict(codec="ffv1",audio=None)),
        ("pcm-only",dict(codec=None,audio="pcm_s32le",hz=32000,ch=2)),
        ("mjpeg-pcm",dict(codec="mjpeg",pix="yuvj420p",audio="pcm_s16le",hz=44100,ch=2)),
        ("i420-pcm",dict(codec="rawvideo",audio="pcm_s16le",hz=22050))
    ]:
        path=media(stock,work,name,**options);source=path.read_bytes()
        observed=match_probe(stock,app,path)
        assert observed["packets"]==match_probe(stock,app,"pipe:0",source)["packets"]
        stock_copy=work/(name+"-stock.avi"); checked=work/(name+"-vive.avi")
        run(copy(stock/"ffmpeg",path,stock_copy));run(copy(cli,path,checked))
        assert checked.read_bytes()==stock_copy.read_bytes(),(name,"seekable container bytes")
        pipe=run(copy(stock/"ffmpeg",path,"pipe:1"))
        assert run(copy(cli,path,"pipe:1"))==pipe
        assert run(copy(cli,"pipe:0","pipe:1"),source)==run(copy(stock/"ffmpeg","pipe:0","pipe:1"),source)
        assert probe(app,"pipe:0",pipe)["packets"]==stock_probe(stock,"pipe:0",pipe)["packets"]
        run(copy(cli,"pipe:0",checked),source)
        pipe_file=work/(name+"-stock-pipe-in.avi")
        run(copy(stock/"ffmpeg","pipe:0",pipe_file),source)
        assert checked.read_bytes()==pipe_file.read_bytes()
        packet_bytes={};decoded_bytes={}
        for s in observed["streams"]:
            video="width" in s;typ="v" if video else "a";spec="0:"+typ+":0"
            payload=run(copy(cli,path,"pipe:1","data",spec))
            assert payload==run(copy(stock/"ffmpeg",path,"pipe:1","data",spec))==run(copy(cli,"pipe:0","pipe:1","data",spec),source)
            raw=decoded(stock/"ffmpeg",checked,video)
            assert raw==decoded(stock/"ffmpeg",path,video)
            packet_bytes[typ]=len(payload);decoded_bytes[typ]=len(raw)
        cases[name]=dict(streams=observed["streams"],packets=len(observed["packets"]),packet_bytes=packet_bytes,
                         decoded_bytes=decoded_bytes,file_bytes=len(checked.read_bytes()),pipe_bytes=len(pipe),
                         source_index=observed["index"],
                         packet_rows=[[p["stream_index"],p["pts"],p["dts"],p["duration"],int(p["pos"]),
                                       int(p["size"]),p["flags"]] for p in observed["packets"]])
    return cases


def riff(data):
    def children(lo,hi):
        while lo<hi:
            tag=data[lo:lo+4];size=struct.unpack_from("<I",data,lo+4)[0]
            assert size!=0xffffffff and lo+8+size+(size&1)<=hi
            if tag in (b"RIFF",b"LIST"):
                yield tag,lo,size,data[lo+8:lo+12]
                yield from children(lo+12,lo+8+size)
            else:yield tag,lo,size,None
            lo+=8+size+(size&1)
    return list(children(0,len(data)))


def pipe_file(args,path):
    with subprocess.Popen(["cat",path],stdout=subprocess.PIPE) as feed:
        try:
            p=subprocess.run(args,stdin=feed.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=60)
        finally:
            feed.stdout.close()
        assert feed.wait(timeout=5)==0 and p.returncode==0,(args,p.stderr[-1000:])
        assert b"Sanitizer:" not in p.stderr and b"runtime error:" not in p.stderr
        return json.loads(p.stdout),p.stderr.decode(errors="replace")


def equal_files(a,b):
    if a.stat().st_size!=b.stat().st_size:return False
    with a.open("rb") as aa,b.open("rb") as bb:
        while True:
            part=aa.read(1<<20)
            if part!=bb.read(1<<20):return False
            if not part:return True


def seeks(stock,app,cli,oracle,work):
    source=work/"ffv1v3-pcm16.avi";small=work/"compact-avix.avi";real=work/"registered-avix.avi"
    run(copy(cli,source,small,segment=18000))
    run([oracle,"sparse",source,real])
    twin=work/"checked-native-avix.avi"
    cmd=copy(cli,source,twin);cmd[-3:-3]=["-metadata_header_padding",str(0x40000000-24000)]
    run(cmd)
    assert equal_files(real,twin),"native 1 GiB rollover bytes differ"
    compact_data=small.read_bytes();tag=next(pos for name,pos,n,k in riff(compact_data) if name==b"idx1")
    no_legacy=work/"opendml-only.avi";no_legacy.write_bytes(mutate(compact_data,tag,b"JUNK"))
    results={}
    for name,path in [("idx1",source),("compact-opendml",small),("opendml-only",no_legacy),("stock-opendml",real)]:
        view=match_probe(stock,app,path);idx=probe(app,path,mode="--index")["index"]
        assert idx["payload_bytes_read"]==0
        if name!="idx1":assert idx["segments"]>=2 and idx["masters"]==2 and idx["leaves"]>=4,idx
        else:assert idx["idx1_entries"]==24
        if name=="opendml-only":assert not idx["idx1_entries"]
        if name in ("compact-opendml","opendml-only"):
            streamed=match_probe(stock,app,"pipe:0",path.read_bytes())
            assert view["packets"]==streamed["packets"]
        seek_rows=[]
        points=[(0,0),(0,2),(0,4),(0,7),(0,10),(1,0),(1,2800),(1,8700),(1,12000)]
        answers=io.BytesIO(run([oracle,"batch",path,*[f"{st}:{ts}" for st,ts in points]],timeout=75))
        by_time={}
        for st,ts in points:
            expected=answers.read(int(answers.readline()))
            by_time[st,ts]=expected
            found=run([app,"--seek",str(st),str(ts),path])
            assert found==expected,(name,st,ts,len(found),len(expected))
            info=json.loads(run([app,"--seek-info",str(st),str(ts),path]))
            seek_rows.append([st,ts,info["dts"],int(info["pos"]),len(found)])
        assert not answers.read()
        assert run([app,"--seek-us","0","1000000",path])==by_time[0,7]
        copy_stock=work/(name+"-canonical-stock.avi");copy_checked=work/(name+"-canonical-checked.avi")
        run(copy(stock/"ffmpeg",path,copy_stock));run(copy(cli,path,copy_checked))
        assert copy_stock.read_bytes()==copy_checked.read_bytes(),(name,"indexed input canonical remux")
        results[name]=dict(logical_bytes=path.stat().st_size,allocated_bytes=path.stat().st_blocks*512,index=idx,seeks=seek_rows)
    assert real.stat().st_size>(1<<30)
    actual,_=pipe_file([app,"--probe","pipe:0"],real)
    expected,stderr=pipe_file([stock/"ffprobe","-v","error","-f","avi","-show_entries",PACKET,"-of","json","pipe:0"],real)
    assert actual["packets"]==expected["packets"]
    results["stock-opendml"]["checked_mux_all_logical_bytes_equal"]=True
    results["stock-opendml"]["checked_allocated_bytes"]=twin.stat().st_blocks*512
    results["stock-opendml"]["real_pipe_packets"]=len(actual["packets"])
    results["stock-opendml"]["registered_large_junk_warning"]="tag JUNK has size" in stderr
    return results


def chunk(tag,data,pad=b"\0"):
    return tag+struct.pack("<I",len(data))+data+(pad if len(data)&1 else b"")


def alternate(stock,app,cli,work):
    src=(work/"ffv1v3-pcm16.avi").read_bytes()
    tree=riff(src);_,m,n,_=next(v for v in tree if v[3]==b"movi")
    physical=[v for v in tree if v[0][:2].isdigit()]
    _,at,length,_=physical[1];after=at+8+length+(length&1)
    junk=chunk(b"JUNK",b"odd",b"\xdc")
    rec=chunk(b"LIST",b"rec "+src[m+12:after])
    movi=chunk(b"LIST",b"movi"+junk+rec+src[after:m+8+n])
    fixed=bytearray(src[:m]+movi)
    _,idx,idxsize,_=next(v for v in tree if v[0]==b"idx1")
    old=bytearray(src[idx+8:idx+8+idxsize])
    for row,(_,pos,_,_) in enumerate(physical):
        # Both the rec list header and the odd ancillary chunk precede all media.
        struct.pack_into("<I",old,16*row+8,pos+len(junk)+12)
    fixed+=chunk(b"idx1",old)
    struct.pack_into("<I",fixed,4,len(fixed)-8)
    path=work/"absolute-rec-odd.avi";path.write_bytes(fixed)
    view=match_probe(stock,app,path)
    match_probe(stock,app,"pipe:0",bytes(fixed))
    out=work/"absolute-stock-remux.avi";ours=work/"absolute-vive-remux.avi"
    run(copy(stock/"ffmpeg",path,out));run(copy(cli,path,ours))
    assert out.read_bytes()==ours.read_bytes()
    return dict(packets=len(view["packets"]),absolute_index_entries=view["index"]["idx1_entries"],
                first_payload_position=int(view["packets"][0]["pos"]))


def mutate(data,pos,field):
    return data[:pos]+field+data[pos+len(field):]


def refusals(app,cli,work):
    src=(work/"ffv1v3-pcm16.avi").read_bytes()
    compact=(work/"compact-avix.avi").read_bytes()
    tree=riff(src);ct=riff(compact)
    idx=next(p for tag,p,n,k in tree if tag==b"idx1")
    mids=[(p,n) for tag,p,n,k in tree if tag==b"00dc"]
    first,size=mids[0];second,n=mids[1]
    ix=next(p for tag,p,n,k in ct if tag==b"ix00")
    master=next(p for tag,p,n,k in ct if tag==b"indx")
    extra=next(p for tag,p,n,k in tree if tag==b"strf")
    stream=next(p for tag,p,n,k in tree if tag==b"strh")
    movi=next(p for _,p,n,k in tree if k==b"movi")
    bad={"bad-form":mutate(src,8,b"WAVE"),"declared-root-too-large":mutate(src,4,struct.pack("<I",len(src)+17)),
         "parent-overrun":mutate(src,movi+4,struct.pack("<I",0xfffffff0)),
         "partial-chunk-header":src[:first+4],"partial-frame":src[:second+8+n-1],
         "short-idx1":src[:-1],"bad-idx1-stride":mutate(src,idx+4,struct.pack("<I",15)),
         "bad-idx1-offset":mutate(src,idx+8+16+8,struct.pack("<I",0x7fffffff)),
         "bad-index-anchor":mutate(src,idx+16,struct.pack("<I",0xdeadbeef)),
         "bad-idx1-length":mutate(src,idx+8+12,struct.pack("<I",size+1)),
         "bad-ffv1-private":mutate(src,extra+8+40,bytes([src[extra+8+40]^1])),
         "zero-stream-rate":mutate(src,stream+8+24,bytes(4)),
         "movi-wrong-stream":mutate(src,first,b"99dc"),
         "unbounded-child":mutate(src,first+4,b"\xff"*4),
         "bad-super-target":mutate(compact,master+8+24,struct.pack("<Q",ix+1)),
         "bad-super-duration":mutate(compact,master+8+24+12,struct.pack("<I",240)),
         "bad-super-span":mutate(compact,master+8+24+8,struct.pack("<I",16)),
         "bad-leaf-count":mutate(compact,ix+8+4,struct.pack("<I",0xfffffff0)),
         "bad-leaf-base":mutate(compact,ix+8+12,struct.pack("<Q",2**64-1)),
         "bad-leaf-target":mutate(compact,ix+8+24,struct.pack("<I",4)),
         "bad-leaf-key":mutate(compact,ix+8+24+4,struct.pack("<I",size|0x80000000))}
    streaming=run(copy(cli,work/"ffv1v3-pcm16.avi","pipe:1"))
    boundary=streaming.index(b"movi")+4
    odd_pos,odd_size=next((p,n) for p,n in mids if n&1)
    info=next(p for t,p,n,k in tree if k==b"INFO")
    bad["nested-info-overrun"]=mutate(src,info+16,struct.pack("<I",0xfffffff0))
    bad["missing-final-odd-pad"]=streaming[:boundary]+src[odd_pos:odd_pos+8+odd_size]
    tiny=chunk(b"00dc",src[first+8:first+8+size])
    for _ in range(35):tiny=chunk(b"LIST",b"rec "+tiny)
    bad["excessive-rec-depth"]=streaming[:boundary]+tiny
    for name,data in bad.items():
        run([app,"--probe","pipe:0"],data,status=1)
        if cli!=app:run(copy(cli,"pipe:0","pipe:1","data","0:v:0"),data,status=1)
    prefix=run(copy(cli,"pipe:0","pipe:1","data","0:v:0"),bad["partial-frame"],status=1)
    assert prefix==src[first+8:first+8+size]
    empty_index=work/"pipe-default-unindexed.avi"
    empty_index.write_bytes(run(copy(cli,work/"ffv1v3-pcm16.avi","pipe:1")))
    assert run([app,"--seek","0","2",empty_index],status=1)==b""
    assert run([app,"--seek","0","2","pipe:0"],b"",status=1)==b""
    path=work/"ffv1v3-pcm16.avi";alias=work/"aliased.avi"
    if alias.exists():alias.unlink()
    os.link(path,alias);run(copy(cli,path,alias),status=1);assert path.read_bytes()==src
    return dict(cases=list(bad),retained_complete_video_prefix=len(prefix),alias_source_unchanged=True,
                absent_index_and_pipe_seeks_refused=True)


def read_exact(stream,n):
    deadline=time.monotonic()+5
    result=bytearray()
    while len(result)<n:
        ready,_,_=select.select([stream],[],[],max(0,deadline-time.monotonic()))
        assert ready,"expected output with stdin writer open"
        part=os.read(stream.fileno(),n-len(result));assert part
        result+=part
    return bytes(result)


def streaming(stock,cli,work):
    path=work/"ffv1v3-pcm16.avi";src=path.read_bytes()
    first=stock_probe(stock,path)["packets"][0]
    pos,n=int(first["pos"]),int(first["size"])
    full_pcm=run(copy(stock/"ffmpeg",path,"pipe:1","data","0:v:0"))
    stock_pipe=run(copy(stock/"ffmpeg",path,"pipe:1"))
    outgoing=int(stock_probe(stock,"pipe:0",stock_pipe)["packets"][0]["pos"])
    for fmt,track,expected,prefix in [("data","0:v:0",full_pcm,n),("avi","0",stock_pipe,outgoing+n)]:
        with subprocess.Popen(copy(cli,"pipe:0","pipe:1",fmt,track),stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(src[:pos+n]);child.stdin.flush()
                assert read_exact(child.stdout,prefix)==expected[:prefix]
                tail,err=child.communicate(src[pos+n:],timeout=10)
                assert child.returncode==0 and tail==expected[prefix:],err
            finally:
                if child.poll() is None:child.kill();child.wait()
    fifo_in,fifo_out=work/"in.fifo",work/"out.fifo"
    for fifo in (fifo_in,fifo_out):
        if not fifo.exists():os.mkfifo(fifo)
    captured=work/"fifo-output.avi"
    def write_fifo():
        with fifo_in.open("wb") as out:out.write(src)
    feeder=Thread(target=write_fifo);feeder.start()
    with captured.open("wb") as output,subprocess.Popen(["cat",fifo_out],stdout=output) as cat:
        try:
            run(copy(cli,fifo_in,fifo_out))
            assert cat.wait(timeout=5)==0
        finally:
            if cat.poll() is None:cat.kill();cat.wait()
            feeder.join(timeout=5)
    assert captured.read_bytes()==stock_pipe and not feeder.is_alive()
    with (work/"closed-output.stderr").open("w+b") as errors, subprocess.Popen(
            copy(cli,"pipe:0","pipe:1"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=errors) as child:
        try:
            child.stdin.write(src[:pos-8]);child.stdin.flush()
            assert read_exact(child.stdout,outgoing-8)==stock_pipe[:outgoing-8]
            child.stdout.close()
            child.stdin.write(src[pos-8:pos+n]);child.stdin.flush()
            status=child.wait(timeout=5)
            errors.seek(0);err=errors.read()
            assert not child.stdin.closed,(status,err[-2000:])
            assert status in (1,-signal.SIGPIPE),(status,err[-2000:])
            assert not any(marker in err for marker in (b"AddressSanitizer",b"UndefinedBehaviorSanitizer",
                                                        b"LeakSanitizer",b"runtime error:",b"ASan runtime")),err[-2000:]
            if status==1:
                assert b"vive-ffmpeg: AVI: packet sink refused" in err,err[-2000:]
        finally:
            if child.poll() is None:child.kill();child.wait()
    return dict(first_input_packet_bytes=n,real_input_writer_open_at_first_extraction=True,
                real_input_writer_open_at_first_muxed_packet=True,identical_completed_pipe_bytes=len(stock_pipe),
                named_fifo_input_output_match=True,closed_output_exits_while_input_writer_open=True,
                closed_output_returncode=status,closed_output_stderr_file="closed-output.stderr")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build",type=Path,required=True);p.add_argument("--app",type=Path,required=True)
    p.add_argument("--cli",type=Path,help="Run every FFmpeg-compatible command through this binary, while --app supplies the standalone probe and seeks.")
    p.add_argument("--work",type=Path,required=True);p.add_argument("--report",type=Path)
    a=p.parse_args();stock=a.stock_build.resolve();app=a.app.resolve();work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    cli=a.cli.resolve() if a.cli else app
    oracle=compile_oracle(stock,work)
    report=dict(stock_pin=PIN,stock_version=run([stock/"ffmpeg","-version"]).decode().splitlines()[0],platform=platform.platform(),
                packet_row_columns=["stream_index","pts","dts","duration","position","bytes","flags"])
    report["media"]=qualify(stock,app,cli,work)
    report["seek"]=seeks(stock,app,cli,oracle,work)
    report["alternate"]=alternate(stock,app,cli,work)
    report["refusal"]=refusals(app,cli,work)
    report["streaming"]=streaming(stock,cli,work)
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(report['media'])} media profiles, {sum(len(x['seeks']) for x in report['seek'].values())} stock seeks, "
          f"{len(report['refusal']['cases'])} malformed inputs and both held writers passed")
