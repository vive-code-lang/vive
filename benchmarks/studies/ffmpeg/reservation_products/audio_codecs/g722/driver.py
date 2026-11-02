"""Registered G.722 predictor, QMF and trellis operations on FATE and ITU speech."""
from pathlib import Path
import subprocess

from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked,original
from reservation_products.audio_codecs.packet_jobs import packet_job


def build(study,args):
    codec_sdk.build(study,args)
    root=study.output(args.cache)
    media=root/"media"
    recordings=study.manifest["recordings"]
    speech=original(args.inputs,"speech",media/"inpsp.bin",recordings["speech"]).read_bytes()
    wire=original(args.inputs,"wire",media/"conf-adminmenu-162.g722",recordings["wire"]).read_bytes()
    native=root/"official/native"
    for width in (6,8):
        for count in (2,16):
            name=f"decode-w{width}-n{count}"
            source=media/(name+".in")
            source.write_bytes(wire[:count*1024])
            gold=media/(name+".pcm")
            gold.write_bytes(subprocess.check_output([native/"decode-counter",str(width),str(count),"native"],
                                                      input=source.read_bytes()))
            if name in study.manifest.get("outputs",{}):
                checked(gold,study.manifest["outputs"][name])
    for samples,count in ((160,1),(320,4)):
        source=media/f"encode-{samples}-{count}.s16"
        source.write_bytes(speech[:2*samples*count])
        for depth in (0,1,3,5):
            name=f"encode-{samples}-{count}-d{depth}"
            gold=media/(name+".wire")
            gold.write_bytes(subprocess.check_output([native/"encode-counter",str(samples),str(count),str(depth),"1"],
                                                      input=source.read_bytes()))
            if name in study.manifest.get("outputs",{}):
                checked(gold,study.manifest["outputs"][name])


def jobs(study,products,work):
    from reservation_products.audio_codecs import issuer_pair
    return issuer_pair.jobs(study,products,work,recorded_jobs)


def recorded_jobs(study,products,work):
    media=study.output(products.cache)/"media"
    result=[]
    def add(name,roles,program,argv,gold,metric,count,source=None):
        label=origin+"-"+name
        if products.requested_jobs and label not in products.requested_jobs:
            return
        calls={role:[study.exe(products,origin+"-"+role).parent/program,*map(str,argv)] for role in roles}
        result.append(packet_job(label,work,calls,gold,metric,count,"packet",stdin=source))
    for origin in ("official","git"):
        for width in (6,8):
            for count in (2,16):
                shape=f"decode-w{width}-n{count}"
                for dispatch in ("native","scalar"):
                    add(shape+"-"+dispatch,("native","bands","decoder"),"decode-counter",
                        [width,count,dispatch],media/(shape+".pcm"),"instructions",count,media/(shape+".in"))
        for samples,count in ((160,1),(320,4)):
            source=media/f"encode-{samples}-{count}.s16"
            for depth in (0,1,3,5):
                shape=f"encode-{samples}-{count}-d{depth}"
                gold=media/(shape+".wire")
                for dsp in (0,1):
                    add(shape+f"-dsp{dsp}",("native","previous","complete"),"encode-counter",
                        [samples,count,depth,dsp],gold,"instructions",count,source)
                repeats=8 if count==1 else 2
                add(shape+"-resident",("native","previous","complete"),"encode-resident",
                    [samples,count,depth,repeats,source,gold],gold,"resident",count*repeats)
    return result
