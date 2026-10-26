"""Compare checked AIFF(-C) PCM with registered FFmpeg and FFprobe 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import platform
import select
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from pipe_test import drain_while_feeding
PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CASES = (("s8",1,8000,8193),("s16be",2,44100,2057),("s24be",3,48000,913),
         ("s32be",4,96000,1025),("s16le",5,32000,1027),("u8",1,11025,8195),
         ("f32be",6,48000,1025),("f64be",8,192000,130),("s24be",7,22050,777),("s16be",1,1,1),("s16be",2,44100,0))
WIDTH = {"s8":1,"s16be":2,"s24be":3,"s32be":4,"s16le":2,"u8":1,"f32be":4,"f64be":8}
FIELDS = ("stream=index,codec_name,codec_type,codec_tag_string,sample_rate,channels,channel_layout,bits_per_sample,"
          "time_base,start_pts,duration_ts,nb_frames,bit_rate:packet=stream_index,pts,dts,duration,size,pos,flags:"
          "format=format_name,format_long_name:format_tags")
TAGS = {"title":"Odd","author":"Vive PCM","copyright":"2026","comment":'quoted "café"'}


def run(args, data=None, expected=0):
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        output, error = drain_while_feeding(child, data or b"", 20)
        assert child.returncode == expected, (list(map(str,args)),child.returncode,error.decode(errors="replace")[-1400:])
        assert b"Sanitizer:" not in error and b"runtime error:" not in error, error
    return output


def samples(fmt, channels, count):
    width=WIDTH[fmt]
    if fmt.startswith("f"):
        kind = ">f" if width==4 else ">d"
        return b"".join(struct.pack(kind, ((i*173%4093)-2046)/2048) for i in range(channels*count))
    return bytes((i*157+i//width*11+95)&255 for i in range(width*channels*count))


def command(app, src, dest, in_fmt, out_fmt, *, rate=None, channels=None, tags=None, finite=False):
    args=[app,"-v","error","-y","-f",in_fmt]
    if rate is not None:args+=["-ar",str(rate),"-ac",str(channels)]
    args+=["-i",src,"-map","0:a:0","-c:a","copy"]
    if finite:args+=["-aiff_finite","1"]
    for k,v in (tags or {}).items():args+=["-metadata",f"{k}={v}"]
    return [*args,"-f",out_fmt,dest]


def stock_probe(fp, path, data=None, raw=False):
    answer=json.loads(run([fp,"-v","error",*(["-fflags","+nofillin"] if raw else []),"-f","aiff",
                           "-show_entries",FIELDS,"-of","json",path],data))
    return {k:answer[k] for k in ("streams","packets","format")}


def compare_probe(app, fp, path, data=None):
    for raw in (False,True):
        expected=stock_probe(fp,path,data,raw)
        actual=json.loads(run([app,"--probe-raw" if raw else "--probe",path],data))
        assert actual==expected,(str(path),raw,actual,expected)
        if raw:
            assert all("pts" not in p and "dts" not in p for p in actual["packets"])
        else:
            elapsed=0
            for p in actual["packets"]:
                assert p["pts"]==p["dts"]==elapsed
                elapsed+=p["duration"]
            result=actual
    return result


def chunk(tag, data, pad=b"\0"):
    return tag+len(data).to_bytes(4,"big")+data+(pad if len(data)%2 else b"")


def form(kind, blocks):
    body=kind+b"".join(blocks)
    return b"FORM"+len(body).to_bytes(4,"big")+body


def split_form(data):
    assert data[:4]==b"FORM" and int.from_bytes(data[4:8],"big")==len(data)-8
    parts=[];i=12
    while i<len(data):
        n=int.from_bytes(data[i+4:i+8],"big")
        parts.append((data[i:i+4],data[i+8:i+8+n]))
        i+=8+n+(n&1)
    assert i==len(data)
    return parts


def qualify(stock, app, probe, work):
    ff,fp=stock/"ffmpeg",stock/"ffprobe"
    versions={x.name:run([x,"-version"]).decode().splitlines()[0] for x in (ff,fp)}
    assert all("version 8.1.1 " in v for v in versions.values()),versions
    work.mkdir(parents=True,exist_ok=True)
    results={}
    for fmt,channels,rate,count in CASES:
        key=f"{fmt}-{channels}-{rate}" + ("-empty" if not count else ""); source=work/(key+".pcm");dest=work/(key+".aiff");out=work/(key+"-vive.aiff")
        payload=samples(fmt,channels,count);source.write_bytes(payload)
        run(command(ff,source,dest,fmt,"aiff",rate=rate,channels=channels,tags=TAGS))
        run(command(app,source,out,fmt,"aiff",rate=rate,channels=channels,tags=TAGS))
        good=dest.read_bytes(); assert out.read_bytes()==good,(key,"file bytes")
        file_info=compare_probe(probe,fp,out)
        pipe_info=compare_probe(probe,fp,"pipe:0",good)
        assert pipe_info==file_info and file_info["format"]["tags"]==TAGS
        for exe in (ff,app):
            assert run(command(exe,"pipe:0","pipe:1","aiff",fmt),good)==payload,(key,"pipe extraction")
        # Decode through FFmpeg's registered codec as well as copying packets.
        assert run([ff,"-v","error","-i",out,"-map","0:a:0","-c:a","pcm_"+fmt,"-f",fmt,"pipe:1"])==payload
        stock_pipe=run(command(ff,"pipe:0","pipe:1",fmt,"aiff",rate=rate,channels=channels,tags=TAGS),payload)
        checked_pipe=run(command(app,"pipe:0","pipe:1",fmt,"aiff",rate=rate,channels=channels,tags=TAGS),payload)
        assert checked_pipe==stock_pipe and checked_pipe[4:8]==bytes(4),key
        run([fp,"-v","error","-f","aiff","-show_streams","pipe:0"],checked_pipe,1)
        placeholder=work/(key+"-placeholder.aiff");placeholder.write_bytes(checked_pipe)
        run([fp,"-v","error","-f","aiff","-show_streams",placeholder],expected=1)
        run([probe,"--probe","pipe:0"],stock_pipe,1)
        for inp,pipe_data in ((source,None),("pipe:0",payload)):
            finite=run(command(app,inp,"pipe:1",fmt,"aiff",rate=rate,channels=channels,tags=TAGS,finite=True),pipe_data)
            assert finite==good,(key,"valid finite pipe must equal seekable stock")
        stock_copy,our_copy=work/(key+"-stock-copy.aiff"),work/(key+"-vive-copy.aiff")
        run(command(ff,dest,stock_copy,"aiff","aiff"))
        run(command(app,dest,our_copy,"aiff","aiff"))
        assert stock_copy.read_bytes()==our_copy.read_bytes(),(key,"container copy")
        results[key]=dict(bytes=len(good),pcm_bytes=len(payload),packets=len(file_info["packets"]),
                          clock=[[p["pts"],p["dts"],p["duration"],p["pos"],p["size"]] for p in file_info["packets"]],
                          stream=file_info["streams"][0],tags=file_info["format"]["tags"])
    return dict(ffmpeg_pin=PIN,versions=versions,platform=platform.platform(),cases=results)


def wire_cases(stock, app, probe, work):
    ff,fp=stock/"ffmpeg",stock/"ffprobe"
    original=(work/"s8-1-8000.aiff").read_bytes()
    parts=dict(split_form(original));comm=chunk(b"COMM",parts[b"COMM"])
    data=parts[b"SSND"][8:];assert len(data)==8193
    sound=chunk(b"SSND",struct.pack(">II",3,29)+b"ofs"+data)
    junk=chunk(b"JUNK",b"abc",b"\xdd")
    main=form(b"AIFF",[junk,comm,sound]); paths={}
    for label,body in (("offset-odd-unknown",main),("ssnd-first",form(b"AIFF",[sound,junk,comm])),
                       ("post-sound-title",form(b"AIFF",[comm,sound,chunk(b"NAME",b"late")]))):
        p=work/(label+".aiff");p.write_bytes(body)
        row=compare_probe(probe,fp,p)
        assert run(command(app,p,"pipe:1","aiff","s8"))==data
        if label=="ssnd-first":
            run([probe,"--probe","pipe:0"],body,1)
            run([fp,"-v","error","-f","aiff","-show_entries",FIELDS,"-of","json","pipe:0"],body,1)
        else:
            via_pipe=compare_probe(probe,fp,"pipe:0",body)
        paths[label]=dict(packet_starts=[v["pos"] for v in row["packets"]],seekable_tags=row["format"].get("tags",{}))
    multichannel=dict(split_form((work/"s24be-3-48000.aiff").read_bytes()))
    late_layout=form(b"AIFF",[chunk(tag,multichannel[tag]) for tag in (b"COMM",b"SSND",b"CHAN")])
    p=work/"post-sound-layout.aiff";p.write_bytes(late_layout)
    seekable=compare_probe(probe,fp,p)["streams"][0]
    streamed=compare_probe(probe,fp,"pipe:0",late_layout)["streams"][0]
    assert seekable["channel_layout"]=="2.1" and "channel_layout" not in streamed
    paths["post-sound-layout"]={"file":seekable["channel_layout"],"pipe":streamed.get("channel_layout")}
    # The 80-bit rate encodes 44,100.5 precisely. FFmpeg rounds it to 44,101.
    rate=struct.pack(">HQ",16383+15,88201<<47)
    fractional=form(b"AIFF",[chunk(b"COMM",parts[b"COMM"][:8]+rate),sound])
    row=compare_probe(probe,fp,"pipe:0",fractional)
    assert row["streams"][0]["sample_rate"]=="44101"
    paths["fractional-rate"]={"reported_hz":row["streams"][0]["sample_rate"]}
    base=dict(split_form((work/"s16le-5-32000.aiff").read_bytes()))
    for tag,fmt,bits in ((b"twos","s16be",16),(b"NONE","s24be",24),(b"in24","s24be",24),(b"in32","s32be",32)):
        payload=samples(fmt,1,5003)
        common=struct.pack(">HIH",1,5003,bits)+base[b"COMM"][8:18]+tag+b"\x03PCM"
        body=form(b"AIFC",[chunk(b"FVER",base[b"FVER"]),chunk(b"COMM",common),chunk(b"SSND",bytes(8)+payload)])
        p=work/(tag.decode()+"-alternate.aifc");p.write_bytes(body)
        row=compare_probe(probe,fp,p)
        assert run(command(app,"pipe:0","pipe:1","aiff",fmt),body)==payload
        a,b=work/f"{fmt}-{tag.decode()}-stock.aiff",work/f"{fmt}-{tag.decode()}-vive.aiff"
        run(command(ff,p,a,"aiff","aiff"));run(command(app,p,b,"aiff","aiff"))
        assert a.read_bytes()==b.read_bytes(),(tag,"alternate remux")
        paths[tag.decode()]=dict(actual_codec_tag=row["streams"][0]["codec_tag_string"],packets=len(row["packets"]))
    return paths


def rejections(stock, app, probe, work):
    original=(work/"s8-1-8000.aiff").read_bytes()
    parts=dict(split_form(original));comm=parts[b"COMM"];snd=parts[b"SSND"];c=chunk(b"COMM",comm);s=chunk(b"SSND",snd)
    incomplete=form(b"AIFF",[c,s])[:-2]
    bad={"short-form":b"FORM\0","overflow-chunk":form(b"AIFF",[b"JUNK\xff\xff\xff\xff"]),
         "partial-packet":incomplete,"missing-odd-pad":form(b"AIFF",[c,s])[:-1],
         "bad-ssnd-offset":form(b"AIFF",[c,chunk(b"SSND",b"\xff\xff\xff\xff"+snd[4:])]),
         "no-comm":form(b"AIFF",[s]),"no-sound":form(b"AIFF",[c]),"duplicate-comm":form(b"AIFF",[c,c,s]),
         "count-mismatch":form(b"AIFF",[chunk(b"COMM",comm[:2]+(23).to_bytes(4,"big")+comm[6:]),s]),
         "bad-rate":form(b"AIFF",[chunk(b"COMM",comm[:8]+b"\xff\xff"+comm[10:]),s]),
         "rate-rounding-overflow":form(b"AIFF",[chunk(b"COMM",comm[:8]+struct.pack(">HQ",16397,2**64-1)),s]),
         "bad-version":form(b"AIFC",[chunk(b"FVER",bytes(4)),c,s]),
         "bad-name":form(b"AIFC",[chunk(b"COMM",comm+b"twos\xff"),s]),
         "unknown-compression":form(b"AIFC",[chunk(b"COMM",comm+b"ima4\0\0"),s])}
    for case,body in bad.items():
        run([probe,"--probe","pipe:0"],body,1)
    run([stock/"ffprobe","-v","error","-f","aiff","-show_streams","pipe:0"],bad["rate-rounding-overflow"],1)
    rejected=run(command(app,"pipe:0","pipe:1","aiff","s8"),incomplete,1)
    assert rejected==snd[8:8+8192],len(rejected)
    original_path=work/"s8-1-8000.aiff"
    alias=work/"input-hardlink.aiff"
    if alias.exists():alias.unlink()
    os.link(original_path,alias)
    run(command(app,original_path,alias,"aiff","aiff"),expected=1)
    assert original_path.read_bytes()==original
    run(command(app,"pipe:0","pipe:1","s16le","aiff",channels=2,rate=48000,finite=True),b"odd",1)
    guarded=work/"existing.aiff";guarded.write_bytes(b"preserved")
    run([app,"-v","error","-y","-f","s24be","-i",work/"s24be-3-48000.pcm","-f","aiff",guarded],expected=2)
    assert guarded.read_bytes()==b"preserved"
    return dict(refused=list(bad),published_before_short_packet=len(rejected),hardlink_input_unchanged=True,
                unsupported_implicit_encoder_preserved_destination=True)


def read_exact(stream,n):
    deadline=time.monotonic()+5
    data=bytearray()
    while len(data)<n:
        read,_,_=select.select([stream],[],[],max(0,deadline-time.monotonic()))
        assert read,"expected bytes while stdin writer remained open"
        piece=os.read(stream.fileno(),n-len(data))
        assert piece,"premature EOF"
        data+=piece
    return bytes(data)


def streaming(stock, app, work):
    src=(work/"s8-1-8000.aiff").read_bytes()
    sound=src.index(b"SSND");pos=sound+16
    args=command(app,"pipe:0","pipe:1","aiff","s8")
    with subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc:
        try:
            proc.stdin.write(src[:pos+4096]);proc.stdin.flush()
            assert read_exact(proc.stdout,4096)==src[pos:pos+4096]
            proc.stdin.write(src[pos+4096:]);proc.stdin.close();proc.stdin=None
            tail,errors=proc.communicate(timeout=10)
            assert proc.returncode==0 and tail==src[pos+4096:pos+8193],errors
        finally:
            if proc.poll() is None:proc.kill();proc.wait()
    raw=work/"s8-1-8000.pcm";pcm=raw.read_bytes()
    def mux(exe,src,dest,finite=False):return command(exe,src,dest,"s8","aiff",rate=8000,channels=1,finite=finite)
    stock_pipe=run(mux(stock/"ffmpeg",raw,"pipe:1"))
    with subprocess.Popen(mux(app,"pipe:0","pipe:1"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc:
        try:
            assert read_exact(proc.stdout,54)==stock_pipe[:54]
            proc.stdin.write(pcm[:4096]);proc.stdin.flush()
            assert read_exact(proc.stdout,4096)==pcm[:4096]
            tail,errors=proc.communicate(pcm[4096:],timeout=10)
            assert proc.returncode==0 and tail==stock_pipe[54+4096:],errors
        finally:
            if proc.poll() is None:proc.kill();proc.wait()
    fifo=work/"out.fifo"
    if not fifo.exists():os.mkfifo(fifo)
    finite=work/"finite.aiff";run(mux(stock/"ffmpeg",raw,finite))
    for exe,finite_mode,expected in ((stock/"ffmpeg",False,stock_pipe),(app,False,stock_pipe),(app,True,finite.read_bytes())):
        with subprocess.Popen(["cat",fifo],stdout=subprocess.PIPE) as reader:
            try:
                run(mux(exe,raw,fifo,finite_mode))
                received,_=reader.communicate(timeout=10)
                assert reader.returncode==0 and received==expected
            finally:
                if reader.poll() is None:reader.kill();reader.wait()
    return dict(first_packet_bytes=4096,input_writer_open_when_packet_arrived=True,
                mux_header_and_4096_bytes_before_input_close=True,named_fifo_default_matches_stock=True,
                named_fifo_finite_matches_seekable_stock=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build",type=Path,required=True)
    parser.add_argument("--app",type=Path,required=True)
    parser.add_argument("--probe-app",type=Path,help="AIFF diagnostic executable when --app is the public vive-ffmpeg")
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--report",type=Path)
    a=parser.parse_args();stock=a.stock_build.resolve();app=a.app.resolve();work=a.work.resolve()
    probe=a.probe_app.resolve() if a.probe_app else app
    report=qualify(stock,app,probe,work)
    report["wire"]=wire_cases(stock,app,probe,work)
    report["refusal"]=rejections(stock,app,probe,work)
    report["streaming"]=streaming(stock,app,work)
    if a.report:a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"{len(report['cases'])} PCM profiles, {len(report['wire'])} wire cases and {len(report['refusal']['refused'])} refusals passed")
