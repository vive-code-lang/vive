"""Exercise registered raw G.726 AVFormat packet custody and complete recording handoff."""
import json
from pathlib import Path
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import original


def build(study,args):
    codec_sdk.build(study,args)
    media=study.output(args.cache)/"media"
    original(args.inputs,"axis",media/"axis.726",study.manifest["recording"])


def jobs(study,products,work):
    source=study.output(products.cache)/"media/axis.726"
    result=[]
    shapes=study.manifest["held_shapes"]
    for origin in ("official","git"):
        programs={r:study.exe(products,origin+"-"+r) for r in ("native","original","numerical")}
        for codec in ("g726","g726le"):
            for name,args in shapes.items():
                label=f"{origin}-{codec}-{name}"
                if products.requested_jobs and label not in products.requested_jobs:
                    continue
                calls={r:[sys.executable,"-I",study.directory/"observe.py",p.parent/"public",source,codec,*map(str,args)]
                       for r,p in programs.items()}
                result.append(Job(label,calls,Path.read_bytes,1,"registered input lifetime"))
            for route in ("file","stdin"):
                label=f"{origin}-{codec}-full-{route}"
                if products.requested_jobs and label not in products.requested_jobs:
                    continue
                calls={r:[p,"-nostdin","-v","error","-f",codec,"-code_size","4","-sample_rate","8000",
                          "-i",source if route=="file" else "pipe:0","-map","0:a:0","-c","copy","-f","data","pipe:1"]
                       for r,p in programs.items()}
                def bytes_checked(path):
                    data=path.read_bytes()
                    if data!=source.read_bytes():
                        raise ValueError("complete G.726 demuxed bytes differ from the radio recording")
                    return data
                result.append(Job(label,calls,bytes_checked,source.stat().st_size,"input byte",
                                  stdin_files={r:source for r in programs} if route=="stdin" else None))
    return result
