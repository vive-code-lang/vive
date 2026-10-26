"""Verify signed BlockGroup padding, decoder trim, and laced priming against stock."""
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
from remux.check import dump_bytes, good, probe, same


def seed(stock, media, work, rate):
    p=work/f"stock-{rate}.mkv"
    good([stock,"-v","error","-y","-i",media,"-map","0:a:0","-c:a","aac","-ac","2","-ar",str(rate),"-f","matroska",p])
    info=probe(stock.with_name("ffprobe"),p,nofill=True)
    return dump_bytes(info["streams"][0]["extradata"]),[pkt["data"] for pkt in info["packets"][:4]]


def segment(config,units,rate,mode,delay,pad,*,first,after=True):
    fmt=element(0xe1,uint(0x9f,2)+element(0xb5,struct.pack(">d",rate))+uint(0x6264,32))
    track=element(0xae,uint(0xd7,257)+uint(0x83,2)+element(0x86,b"A_AAC")+uint(0x9c,1)+
                  uint(0x56aa,delay)+element(0x63a2,config)+fmt)
    unit_ms=(1024*1000+rate//2)//rate
    payloads=units[:3] if first else units[1:4]
    if mode==2: payloads=[payloads[0]]*3
    payload=lace_wire(payloads,mode) if mode else payloads[0]
    encoded=element(0xa1,block(257,0 if first else unit_ms,mode<<1,payload))
    length=uint(0x9b,unit_ms*(len(payloads) if mode else 1))
    group=element(0xa0,(encoded+length+pad) if after else (pad+length+encoded))
    prefix=b"" if first else element(0xa3,block(257,0,128,units[0]))
    return document(track,cluster(prefix+group,time=0),scale=1000000)


def signed(ns):
    width=next(n for n in range(1,9) if -(1<<(8*n-1))<=ns<(1<<(8*n-1)))
    return element(0x75a2,ns.to_bytes(width,"big",signed=True))


def check_case(stock,probe_app,client,oracle,path,expected):
    totals=compare(probe_app,stock,path,decode=False)
    source=path.read_bytes()
    indexed=rows(probe_app,path,stream=False,all_tracks=True)
    streamed=rows(probe_app,path,stream=True,all_tracks=True)
    if streamed["header"][0][0]==ABSENT: streamed["header"][0][0]=len(source)
    same("all mapped and streamed metadata",streamed,indexed)
    packets=indexed["packet"]
    native={t[1]:t[2:] for t in indexed["trim"]}
    obs=json.loads(good([stock.with_name("ffprobe"),"-v","error","-show_packets","-of","json",path]).stdout)["packets"]
    trims=[]
    envelope=bytearray()
    metadata=indexed["track"][0]
    extra=source[metadata[11]:metadata[11]+metadata[12]]
    envelope.extend(struct.pack("<I",len(extra))+extra)
    for p,q in zip(packets,obs):
        sd=next((v for v in q.get("side_data_list",[]) if v.get("side_data_type")=="Skip Samples"),None)
        observed=native.get(p[7])
        same("skip side data present",observed is not None,sd is not None)
        leading,trailing=(sd["skip_samples"],sd["discard_padding"]) if sd else (0,0)
        if sd:
            same("leading and trailing samples",observed[:2],[leading,trailing])
            raw_ns=observed[2] if observed[2]<(1<<63) else observed[2]-(1<<64)
        else:
            raw_ns=0
        trims.append([leading,trailing,int(sd is not None),raw_ns])
        envelope.extend(struct.pack("<III",p[8],leading,trailing)+source[p[7]:p[7]+p[8]])
    same("authored signed nanoseconds and laced state",trims,expected)
    codec={4:"flac",5:"ffv1",6:"aac"}[metadata[9]]
    video=codec=="ffv1"
    fmt_args=(["-fps_mode","passthrough","-pix_fmt","yuv420p","-c:v","rawvideo","-threads:v","1","-f","rawvideo"] if video
              else ["-c:a","pcm_f32le" if codec=="aac" else "pcm_s16le","-f","f32le" if codec=="aac" else "s16le"])
    coordinates=[str(metadata[3]),str(metadata[4])] if video else ["0","0"]
    pdf=pipe_output([oracle,codec,*coordinates],envelope)
    original=good([stock,"-v","error","-i",path,"-map","0:0",*fmt_args,"-"]).stdout
    same("exact output through direct AVCodec skip/discard",pdf,original)
    mode="data-v" if video else "data-a"
    raw=good(copy_args(stock,path,"-",mode)).stdout
    same("copy does not edit compressed packets",good(copy_args(client,path,"-",mode)).stdout,raw)
    same("real stdin copy",pipe_output(copy_args(client,"-","-",mode),source),raw)
    return {"packets":len(packets),"packet_bytes":totals["payload_bytes"],"decoded_bytes":len(pdf),"codec":codec,"trims":trims}


def additional_codecs(stock,probe_app,client,oracle,media,work):
    outcomes={}
    for name,encoded in (("flac",["-map","0:a:0","-c:a","flac","-sample_fmt","s16","-ar","48000","-ac","1"]),
                         ("ffv1",["-map","0:v:0","-c:v","ffv1","-level","3","-threads:v","1"])):
        src=work/(name+"-source.mkv")
        good([stock,"-v","error","-y","-i",media,*encoded,"-f","matroska",src])
        checked=rows(probe_app,src,stream=False,all_tracks=True)
        t=checked["track"][0]; data=src.read_bytes()
        extra=element(0x63a2,data[t[5]:t[5]+t[6]])
        packets=[data[p[7]:p[7]+p[8]] for p in checked["packet"][:2]]
        if name=="ffv1":
            track=tracks(include_audio=False,codec=b"V_FFV1",extra=extra)
            number=129; tail=0
        else:
            fmt=element(0xe1,uint(0x9f,1)+element(0xb5,struct.pack(">d",48000))+uint(0x6264,16))
            track=element(0xae,uint(0xd7,257)+uint(0x83,2)+element(0x86,b"A_FLAC")+extra+fmt)
            number=257; tail=48
        group=element(0xa0,element(0xa1,block(number,0,2,lace_wire(packets,1)))+uint(0x9b,80)+signed(1000000))
        out=work/(name+"-laced-padding.mkv");out.write_bytes(document(track,cluster(group,time=0),scale=1000000))
        outcomes[out.stem]=check_case(stock,probe_app,client,oracle,out,[[0,tail,1,1000000]]*len(packets))
    return outcomes


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for opt in ("stock-build","probe","client","work","report","media"):
        ap.add_argument("--"+opt,type=Path,required=True)
    a=ap.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    stock=a.stock_build/"ffmpeg";oracle=build_oracle(a.stock_build,a.work)
    seeds={r:seed(stock,a.media,a.work,r) for r in (44100,8000)}
    specs=[
        ("plain-tail",44100,0,0,1000000,True,0,44),("plain-head",44100,0,0,-1000000,True,44,0),
        ("xiph-initial-tail",44100,1,23219955,1000000,True,0,44),
        ("xiph-initial-head",44100,1,23219955,-1000000,True,44,0),
        ("fixed-later-tail",44100,2,23219955,1000000,False,0,44),
        ("ebml-later-head",44100,3,23219955,-1000000,False,44,0),
        ("tiny-stored",44100,1,0,1,True,0,0),("negative-tiny-stored",44100,3,0,-1,True,0,0),
        ("literal-zero",44100,2,0,0,True,0,0),
        ("half-sample-up",8000,0,0,62500,False,0,1),("half-sample-down",8000,3,0,-62500,False,1,0)]
    results={}
    for n,r,mode,delay,ns,first,start,end in specs:
        cfg,units=seeds[r]
        p=a.work/(n+".mkv");p.write_bytes(segment(cfg,units,r,mode,delay,signed(ns),first=first,after=not n.endswith("head")))
        tail=[[start,end,int(ns!=0),ns] for _ in range(3 if mode else 1)]
        if first:
            if delay: tail[0]=[1024,0,1,ns]
        else:
            tail.insert(0,[1024,0,1,0] if delay else [0,0,0,0])
        results[n]=check_case(stock,a.probe,a.client,oracle,p,tail)
    # The pinned muxer writes DiscardPadding for each AVPacket with end trim.
    # Forty-four 44.1-kHz samples serialize as 997732 ns in the new groups.
    remux=a.work/"stock-remux-tail.mkv"
    good([stock,"-v","error","-y","-copyts","-i",a.work/"fixed-later-tail.mkv","-c","copy","-f","matroska",remux])
    results[remux.stem]=check_case(stock,a.probe,a.client,oracle,remux,[[1024,0,1,0]]+[[0,44,1,997732]]*3)
    results.update(additional_codecs(stock,a.probe,a.client,oracle,a.media,a.work))
    cfg,units=seeds[44100]
    negatives={"duplicate":(signed(1)+signed(-1),"packet"),"nine-byte":(element(0x75a2,b"\0"*9),"packet"),
               "sample-count-overflow":(signed((1<<63)-1),"padding")}
    named=a.work/"existing.data";sentinel=b"owned output\0\xff";named.write_bytes(sentinel)
    for name,(padding,stage) in negatives.items():
        payload=segment(cfg,units,44100,1,23219955,padding,first=True)
        for cmd,diagnostic in (([a.probe,"--stream","-"],stage+" refused with all"),
                               (copy_args(a.client,"-",named,"data-a"),"Matroska "+stage+" refused"),
                               (copy_args(a.client,"-","-","data-a"),"Matroska "+stage+" refused")):
            result=subprocess.run(cmd,input=payload,capture_output=True,timeout=10)
            check_refusal(cmd,result,diagnostic.encode())
        same("named sink preserved",named.read_bytes(),sentinel)
    # This exact two-pipe input exposed a blocked single-thread writer/drainer
    # on macOS. Check repeated success against the named stock reference.
    duplex=a.work/"half-sample-up.mkv"
    wire=duplex.read_bytes()
    reference=good(copy_args(stock,duplex,"-","data-a")).stdout
    for _ in range(8):
        same("matched real duplex pipes",pipe_output(copy_args(a.client,"pipe:0","pipe:1","data-a"),wire),reference)
    receipt={"cases":results,"refusals":list(negatives),
             "duplex":{"input_bytes":len(wire),"output_bytes":len(reference),"replays":8}}
    a.report.write_text(json.dumps(receipt,indent=2)+"\n")
    print(f"{len(results)} signed padding and {len(negatives)} refusal cases passed")


if __name__=="__main__":
    main()
