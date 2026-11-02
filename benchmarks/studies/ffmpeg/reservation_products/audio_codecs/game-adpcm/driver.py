"""Reissue the game audio registrations and measure the original recorded packet shapes."""
import json
from pathlib import Path
import struct
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked,original
from . import fixtures


def packets(data):
    result=[]
    offset=0
    while offset<len(data):
        n=struct.unpack_from(">I",data,offset)[0]
        offset+=4
        result.append(data[offset:offset+n])
        offset+=n
    return result


def build(study,args):
    codec_sdk.build(study,args)
    root=study.output(args.cache)
    media=root/"media"
    table=study.source(args.sources,"initial")/"ports/ffmpeg/adpcm/ima_steps.vive"
    steps=list(map(int,table.read_text().split("table ima_step u16")[1].split("end")[0].split()))
    recordings=study.manifest["recordings"]
    wave=original(args.inputs,"wave",media/"luckynight.wav",recordings["wave"])
    demo=original(args.inputs,"demo",media/"sample.hvqm",recordings["demo"])
    audio=fixtures.audio(wave)
    shapes={}
    def save(name,kind,ch,wire,pcm,lengths,roles):
        tape=media/(name+".tape")
        tape.write_bytes(fixtures.tape(wire))
        gold=media/(name+".pcm")
        gold.write_bytes(pcm)
        for path,key in ((tape,"tape"),(gold,"pcm")):
            expected=study.manifest["witnesses"].get(name,{}).get(key)
            if expected:
                checked(path,expected)
        offset=0
        digest=0
        for size in lengths:
            end=offset+size*ch*2
            digest+=struct.unpack_from("<H",pcm,offset)[0]+struct.unpack_from("<H",pcm,end-2)[0]
            offset=end
        if offset!=len(pcm):
            raise ValueError("incomplete recorded game audio geometry")
        shapes[name]={"kind":kind,"channels":ch,"frames":len(wire),"samples":len(pcm)//2,"digest":digest,"roles":roles}
    for kind,ch in (("dat4",1),("dat4",2),("dat4",14),("mtf",1),("mtf",2)):
        coded,pcm=fixtures.encode(kind,steps,ch,audio[:56*64],56)
        file=media/f"{kind}-{ch}.{'fwse' if kind=='mtf' else 'musx'}"
        file.write_bytes(fixtures.container(kind,ch,coded))
        split=media/f"{kind}-{ch}.packets"
        subprocess.run([root/"official/native/packet-tape",file,split],check=True)
        actual=packets(split.read_bytes())
        roles=["native-fixed","initial","optimized","shared"]
        lengths=[len(p)*2//ch for p in actual] if kind=="mtf" else [56]*len(actual)
        save(f"{kind}-{ch}-demuxed",kind,ch,actual,pcm,lengths,roles)
        if kind=="mtf":
            save(f"{kind}-{ch}-small-packets",kind,ch,coded,pcm,[56]*len(coded),roles)
    for kind,ch in (("magix",2),("hvqm4",1),("hvqm4",2)):
        for block in (64,1024):
            wire,pcm=fixtures.encode(kind,steps,ch,audio,block)
            save(f"{kind}-{ch}-record-{block}",kind,ch,wire,pcm,[block]*len(wire),["native-fixed","gpl","shared"])
    wire,pcm=fixtures.hvqm2(demo,steps)
    save("hvqm2-demo","hvqm2",1,wire,pcm,[struct.unpack_from(">I",p,2)[0] for p in wire],["native","native-fixed","hvqm2"])
    (media/"shapes.json").write_text(json.dumps(shapes,indent=2)+"\n")


def jobs(study,products,work):
    from reservation_products.audio_codecs import issuer_pair
    return issuer_pair.jobs(study,products,work,recorded_jobs)


def recorded_jobs(study,products,work):
    media=study.output(products.cache)/"media"
    shapes=json.loads((media/"shapes.json").read_text())
    result=[]
    for origin in ("official","git"):
        for name,shape in shapes.items():
            label=origin+"-"+name
            if products.requested_jobs and label not in products.requested_jobs:
                continue
            repeats=4 if name=="hvqm2-demo" else 8
            def commands(action):
                return {r:[sys.executable,"-I",study.directory/"observe.py",action,
                           study.exe(products,origin+"-"+r).parent/"registered",shape["kind"],str(shape["channels"]),
                           str(repeats),media/(name+".tape"),media/(name+".pcm"),work/(label+"-"+r+".pcm"),
                           str(shape["frames"]),str(shape["digest"])] for r in shape["roles"]}
            result.append(Job(label,commands("measure"),Path.read_bytes,shape["samples"]*repeats,"decoded channel sample",
                              qualification=commands("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
    return result
