"""Compare actual ALAC programs on iTunes packets, Apple-created streams, files, pipes and native containers."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import wave
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parents[1]))
from alac.decoder.fixtures import extract

def execute(ff,path,fmt,pipe=False,threads=1,seek=None):
    cmd=[ff,"-nostdin","-v","error","-threads",str(threads)]
    if seek is not None:cmd+=["-ss",str(seek)]
    cmd+=["-i","pipe:0" if pipe else path,"-map","0:a:0","-c:a","pcm_"+fmt,"-f",fmt,"pipe:1"]
    p=subprocess.run(cmd,input=path.read_bytes() if pipe else None,capture_output=True)
    notes=re.sub(rb" @ 0x[0-9a-fA-F]+\]",b"]",p.stderr).decode(errors="replace").splitlines()
    return p.returncode,p.stdout,sorted(notes)

def remux(ff,path,dest,flags=()):
    subprocess.run([ff,"-nostdin","-y","-v","error","-i",path,"-map","0:a:0","-c:a","copy",*flags,dest],check=True)

def apple_decode(exe,config,packets):
    data=b"".join(struct.pack(">I",len(x))+x for x in [config,*packets])
    return subprocess.check_output([exe],input=data)

def reference_wav(src,dest):
    data=src.read_bytes();assert data[:4]==b"RIFF" and data[8:12]==b"WAVE"
    ck=12;fields=None;pcm=None
    while ck+8<=len(data):
        tag=data[ck:ck+4];n=int.from_bytes(data[ck+4:ck+8],"little");payload=data[ck+8:ck+8+n]
        if tag==b"fmt ":fields=struct.unpack("<HHIIHH",payload[:16])
        if tag==b"data":pcm=payload;break
        ck+=8+n+(n&1)
    assert fields and pcm
    _,ch,hz,_,_,bps=fields
    with wave.open(str(dest),"wb") as writer:
        writer.setparams((ch,bps//8,hz,len(pcm)*8//bps//ch,"NONE","not compressed"));writer.writeframes(pcm)
    return pcm,bps

def presentation(ffprobe,path,expected,vendor,pipe):
    cfg,pkts=extract(ffprobe,path)
    f=subprocess.run([ffprobe,"-v","error","-select_streams","a:0","-show_packets","-show_entries",
                      "packet=duration:packet_side_data=skip_samples,discard_padding","-of","json","pipe:0" if pipe else path],
                     input=path.read_bytes() if pipe else None,capture_output=True)
    meta=json.loads(f.stdout).get("packets",[])
    if not meta:return expected,0,0
    side=[(i,z) for i,packet in enumerate(meta) for z in packet.get("side_data_list",[]) if "discard_padding" in z or "skip_samples" in z]
    if not side:return expected,0,0
    assert len(side)==1 and side[0][0]==len(pkts)-1
    padding=side[0][1]["discard_padding"];assert side[0][1]["skip_samples"]==0
    stride=cfg[21]*((cfg[17]+7)//8);last=len(apple_decode(vendor,cfg,pkts[-1:]))//stride
    trim=padding if padding<=last else 0
    return expected[:-trim*stride] if trim else expected,padding,trim

def grade(a):
    a.work.mkdir(parents=True,exist_ok=True);apps=[a.stock, a.candidate]
    native=apps[0]/"ffmpeg";pr=apps[0]/"ffprobe";result={k:[] for k in ("containers","programs","original_packets","vendor","seeks")}
    basecfg,original_packets=extract(pr,a.original);vendor=apple_decode(a.apple,basecfg,original_packets)
    assert len(original_packets)==128 and len(vendor)==2097108
    files=[(a.original,"s16le",vendor,"original iTunes M4A")]
    for name,ext,flags in (("fast","m4a",("-movflags","+faststart")),("remux","mkv",()),("remux","caf",())):
        target=a.work/(name+"."+ext);remux(native,a.original,target,flags)
        config,packets=extract(pr,target);assert packets==original_packets and config==basecfg,(name,len(packets),len(config))
        files.append((target,"s16le",vendor,"same original packets remuxed"))
        result["original_packets"].append(dict(file=target.name,packets=len(packets),compressed=sum(map(len,packets)),cookie=len(config)))
    for medium in a.reference:
        simple=a.work/(medium.stem+"-pcm.wav");pcm,bits=reference_wav(medium,simple)
        encoded=a.work/(medium.stem+"-apple.caf")
        subprocess.run([a.convert,simple,encoded],check=True,capture_output=True)
        config,packets=extract(pr,encoded);apple=apple_decode(a.apple,config,packets)
        assert apple==pcm,(medium,len(apple),len(pcm))
        files.append((encoded,"s16le" if bits==16 else "s24le",pcm,"Apple encoder from original reference PCM"))
        result["vendor"].append(dict(source=medium.name,depth=bits,wire=encoded.stat().st_size,pcm=len(pcm),packets=len(packets)))
    for file,fmt,expected,origin in files:
        file_pcm,padding,discarded=presentation(pr,file,expected,a.apple,False)
        for ff in apps:
            rc,out,notes=execute(ff/"ffmpeg",file,fmt)
            assert rc==0 and out==file_pcm and not notes,(ff,file,rc,len(out),len(file_pcm),notes[:3])
        for pipe in (False,True):
            presented,padding,discarded=presentation(pr,file,expected,a.apple,pipe)
            meta=[]
            for app in apps:
                p=subprocess.run([app/"ffprobe","-v","error","-select_streams","a:0","-show_entries","stream=codec_name,channels,sample_rate,bits_per_raw_sample,extradata_size:format=format_name","-of","json","pipe:0" if pipe else file],
                                 input=file.read_bytes() if pipe else None,capture_output=True)
                notes=re.sub(rb" @ 0x[0-9a-fA-F]+\]",b"]",p.stderr).decode(errors="replace").splitlines()
                meta.append((p.returncode,json.loads(p.stdout),sorted(notes)))
            assert meta[0] == meta[1],(file,pipe,meta)
            result["containers"].append(dict(file=file.name,source=origin,pipe=pipe,returncode=meta[0][0],probe=meta[0][1],notes=meta[0][2],discard_padding=padding,actually_trimmed=discarded))
            for threads in (1,3,8):
                vals=[execute(app/"ffmpeg",file,fmt,pipe,threads) for app in apps]
                assert vals[0] == vals[1],(file,fmt,pipe,threads,[(r,len(v),e[:4]) for r,v,e in vals])
                rc,out,notes=vals[0]
                if rc==0 and not notes:assert out==presented,(file,pipe,threads,len(out),len(presented))
                result["programs"].append(dict(file=file.name,source=origin,pipe=pipe,threads=threads,returncode=rc,pcm=len(out),messages=notes))
        for t in (0.04,1.375,6.125):
            vals=[execute(app/"ffmpeg",file,fmt,seek=t) for app in apps]
            assert vals[0] == vals[1];rc,pcm,notes=vals[0]
            assert rc==0 and not notes
            result["seeks"].append(dict(file=file.name,seconds=t,pcm=len(pcm)))
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("stock","candidate","work","original","report","apple","convert"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--reference",nargs="+",required=True,type=Path)
    a=p.parse_args();r=grade(a);a.report.write_text(json.dumps(r,indent=2)+"\n");print({k:len(v) for k,v in r.items()})
