"""Grade V_FFV1, AAC-LC decoder initialization, and the first packet's sample skip."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from matroska.check import ABSENT, block, cluster, compare, document, element, lace_wire, tracks, uint
from matroska.codec_check import build_oracle
from matroska.command_check import check_refusal
from pipe_test import pipe_output
from matroska.stream_check import copy_args, rows
from remux.check import good, probe, same


def make(ffmpeg, media, work):
    cases={}
    for name,rate,channels,revision in (("mono16",16000,1,3),("stereo44",44100,2,3),
                                        ("stereo48",48000,2,3),("six48",48000,6,3),
                                        ("ffv1-inline",48000,1,1)):
        dest=work/(name+".mkv")
        good([ffmpeg,"-v","error","-y","-i",media,"-map","0:v:0","-map","0:a:0","-c:v","ffv1","-level",str(revision),
              "-threads:v","1","-c:a","aac","-profile:a","aac_low","-ar",str(rate),"-ac",str(channels),"-f","matroska",dest])
        cases[name]=dest
    return cases


def author(probe_app,stock,original,work):
    media=probe(stock.with_name("ffprobe"),original,nofill=True)
    data=original.read_bytes()
    obs=rows(probe_app,original,stream=False,all_tracks=True)
    video,audio=obs["track"]
    vinit=data[video[11]:video[11]+video[12]]
    v=[p for p in media["packets"] if p["stream_index"]==0]
    key=next(p["data"] for p in v if "K" in p["flags"])
    pred=next(p["data"] for p in v if "K" not in p["flags"])
    # The FFV1 range-coded key bit corrects the deliberately inverted container flags.
    cfg=element(0x63a2,vinit)
    vw=tracks(codec=b"V_FFV1",include_audio=False,extra=cfg)
    parts=[(pred,128),(key,0),(pred,0)]
    custom=work/"ffv1-misflagged.mkv"
    custom.write_bytes(document(vw,cluster(b"".join(element(0xa3,block(129,i,flags,p)) for i,(p,flags) in enumerate(parts)),time=0),scale=1000000))
    init=data[audio[11]:audio[11]+audio[12]]
    samples=[p["data"] for p in media["packets"] if p["stream_index"]==1][:3]
    # Half a Segment tick rounds up, but a half millisecond is only 22 audio
    # samples at 44.1 kHz. The three Xiph laces share that one initial skip.
    fmt=element(0xe1,uint(0x9f,2)+element(0xb5,struct.pack(">d",44100))+uint(0x6264,32))
    at=element(0xae,uint(0xd7,257)+uint(0x83,2)+element(0x86,b"A_AAC")+uint(0x9c,1)+
               uint(0x56aa,500000)+element(0x63a2,init[:2])+fmt)
    group=element(0xa0,uint(0x9b,70)+element(0xa1,block(257,0,2,lace_wire(samples,1))))
    laced=work/"aac-laced-half-tick.mkv"
    laced.write_bytes(document(at,cluster(group,time=0),scale=1000000))
    return {"ffv1-misflagged":custom,"aac-laced-half-tick":laced}


def grade(stock,probe_app,client,oracle,path,decode=True):
    totals=compare(probe_app,stock,path,decode=False)
    mapped=rows(probe_app,path,stream=False,all_tracks=True)
    streamed=rows(probe_app,path,stream=True,all_tracks=True)
    if streamed["header"][0][0]==ABSENT: streamed["header"][0][0]=path.stat().st_size
    same("all fields and sample skips on the real pipe",streamed,mapped)
    ffprobe=stock.with_name("ffprobe")
    upstream=json.loads(good([ffprobe,"-v","error","-fflags","+noparse+nofillin","-show_packets","-show_streams","-of","json",path]).stdout)
    data=path.read_bytes()
    skips={p[1]:p[2] for p in mapped["skip"]}
    decoded={}
    for index,(t,stream) in enumerate(zip(mapped["track"],upstream["streams"])):
        number,codec=t[1],t[9]
        assert codec in (5,6)
        frames=[p for p in mapped["packet"] if p[3]==number]
        reference=[p for p in upstream["packets"] if p["stream_index"]==index]
        same("demux clock",[(p[4],p[10]) for p in frames],
             [(p.get("pts",1<<63)&ABSENT,p.get("duration",0)) for p in reference])
        stock_skips=[next((d["skip_samples"] for d in p.get("side_data_list",[]) if d.get("side_data_type")=="Skip Samples"),0) for p in reference]
        same("per access-unit skip", [skips.get(p[7],0) for p in frames], stock_skips)
        v=codec==5
        mode="data-v" if v else "data-a"
        output=good(copy_args(stock,path,"-",mode)).stdout
        same("stored bytes, regular",good(copy_args(client,path,"-",mode)).stdout,output)
        same("stored bytes, pipe",pipe_output(copy_args(client,"pipe:0","pipe:1",mode),data),output)
        same("native codec mapping preserves the original private span",(t[5],t[6]),(t[11],t[12]))
        init=data[t[11]:t[11]+t[12]]
        desc={"packets":len(frames),"codec_private_bytes":len(init),"data_mux_bytes":len(output)}
        if not v:
            delay=next(d for d in mapped["delay"] if d[0]==number)
            same("track initial priming",delay[3],stream.get("initial_padding",0))
            desc.update(codec_delay_ns=delay[1],delay_ticks=delay[2],initial_skip=delay[3],first_pts=reference[0].get("pts"))
        if decode:
            envelope=[struct.pack("<I",len(init)),init]
            for f,n in zip(frames,stock_skips):
                envelope.extend((struct.pack("<III",f[8],n,0),data[f[7]:f[7]+f[8]]))
            output_format=["-fps_mode","passthrough","-pix_fmt",stream["pix_fmt"],"-threads:v","1","-c:v","rawvideo","-f","rawvideo"] if v else ["-c:a","pcm_f32le","-f","f32le"]
            actual=pipe_output([oracle,stream["codec_name"],str(t[3] if v else 0),str(t[4] if v else 0)],b"".join(envelope))
            expected=good([stock,"-v","error","-i",path,"-map","0:"+str(index),*output_format,"-"]).stdout
            same("independent decoder consumed checked config/packet/skip",actual,expected)
            desc.update(decoded_bytes=len(expected))
        decoded[stream["codec_name"]]=desc
    return {"packets":totals["packets"],"payload_bytes":totals["payload_bytes"],"tracks":decoded}


def malformed(client,probe_app,source,work):
    data=source.read_bytes()
    observe=rows(probe_app,source,stream=False,all_tracks=True)
    v,a=observe["track"]
    vc=v[11]+v[12]-1
    ac=a[11]
    vals={"ffv1_config_crc":(vc,data[vc]^1),"aac_object_type":(ac,0x2a),
          "aac_rate_disagrees":(ac,0x13),"aac_reserved_frequency":(ac,0x16),
          "aac_channel_config_disagrees":(ac+1,0x18),"aac_short_frame_form":(ac+1,0x14),
          "aac_sbr_present":(ac+4,0x80),"aac_reserved_extension":(ac+2,0x55)}
    sentinel=b"untainted named output"
    for name,(idx,replacement) in vals.items():
        candidate=bytearray(data); assert candidate[idx]!=replacement,name
        candidate[idx]=replacement
        dest=work/(name+".out");dest.write_bytes(sentinel)
        for args,mapped in (([probe_app,"--all","-"],False),(copy_args(client,"-",dest,"data-a"),True),(copy_args(client,"-","-","data-a"),True)):
            r=subprocess.run(args,capture_output=True,input=candidate,timeout=10)
            check_refusal(args,r,b"Matroska selection refused" if mapped else b"selection refused with all")
        same("unpublished named output",dest.read_bytes(),sentinel)
    return list(vals)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for field in ("stock-build","probe","client","media","work","report"):
        ap.add_argument("--"+field,type=Path,required=True)
    ap.add_argument("--ffv1",type=Path,nargs="*",default=[])
    a=ap.parse_args(); a.work.mkdir(parents=True,exist_ok=True); stock=a.stock_build/"ffmpeg"
    paths=make(stock,a.media,a.work); paths.update(author(a.probe,stock,paths["stereo44"],a.work))
    paths.update({p.stem:p for p in a.ffv1})
    oracle=build_oracle(a.stock_build,a.work)
    verdict={name:grade(stock,a.probe,a.client,oracle,p,decode=name!="ffv1-misflagged") for name,p in paths.items()}
    rejects=malformed(a.client,a.probe,paths["stereo44"],a.work)
    a.report.write_text(json.dumps({"cases":verdict,"refusals":rejects},indent=2)+"\n")
    print(f"{len(verdict)} independent FFV1/AAC comparisons and {len(rejects)} refusals passed")


if __name__=="__main__":
    main()
