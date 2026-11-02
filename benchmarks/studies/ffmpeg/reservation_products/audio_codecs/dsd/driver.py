import json
from pathlib import Path
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import original
from . import dst


CODECS=("dsd_lsbf","dsd_lsbf_planar","dsd_msbf","dsd_msbf_planar")


def held_bytes(codec, first, pcm):
    wire=first
    if "lsbf" in codec:
        wire=bytes(int(f"{value:08b}"[::-1],2) for value in wire)
    if "planar" in codec:
        wire=wire[::2]+wire[1::2]
    words=[pcm[i:i+4] for i in range(0,56,4)]
    return wire+b"".join(words[::2])+b"".join(words[1::2])


def build(study,args):
    codec_sdk.build(study,args)
    out=study.output(args.cache)
    media=out/"media"
    data=original(args.inputs,"raw",media/"stereo.dsd",study.manifest["media"]["raw"])
    movie=original(args.inputs,"dff",media/"stereo.dff",study.manifest["media"]["dff"])
    first=data.read_bytes()[:65536]
    (media/"first.dsd").write_bytes(first)
    decoded=subprocess.check_output([out/"official/native/ffmpeg","-v","error","-nostdin","-threads","1",
                                     "-i",movie,"-map","0:a:0","-c:a","pcm_f32le","-f","f32le","-"])
    if len(decoded)!=8467200:
        raise ValueError("incomplete producer DFF")
    (media/"complete.pcm").write_bytes(decoded)
    (media/"first.pcm").write_bytes(decoded[:262144])
    for codec in CODECS:
        (media/(codec+".held")).write_bytes(held_bytes(codec,first[:14],decoded[:56]))
    dst.build(study,args,media)


def jobs(study,products,work):
    out=study.output(products.cache)
    media=out/"media"
    result=[]
    for origin in ("official","git"):
        production=("native","draft","previous","complete")
        shapes=[(codec,codec.replace("_","-"),production) for codec in CODECS]
        shapes.append(("dsd_msbf","coefficient-controls",("native","draft",*study.manifest["experimental_providers"])))
        for codec,label,arms in shapes:
            programs={arm:study.exe(products,origin+"-"+arm).parent for arm in arms}
            name=f"{origin}-{label}-instructions"
            if products.requested_jobs and name not in products.requested_jobs:
                continue
            def commands(mode):
                return {arm:[sys.executable,"-I",study.directory/"observe.py",mode,folder/"equivalent",codec,
                            media,work/(name+"-"+arm)] for arm,folder in programs.items()}
            result.append(Job(name,commands("count"),Path.read_bytes,65536,"coded byte",
                              qualification=commands("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
        name=origin+"-resident-dff"
        if not products.requested_jobs or name in products.requested_jobs:
            programs={arm:study.exe(products,origin+"-"+arm).parent for arm in production}
            timed={arm:[folder/"resident",media/"stereo.dff"] for arm,folder in programs.items()}
            qualified={arm:[folder/"ffmpeg","-v","error","-nostdin","-threads","1","-i",media/"stereo.dff",
                            "-map","0:a:0","-c:a","pcm_f32le","-f","f32le","-"] for arm,folder in programs.items()}
            def observe(path):
                data=path.read_bytes()
                if data!=(media/"complete.pcm").read_bytes():
                    raise ValueError("complete DFF decode differs")
                return data
            def clock(path):
                fields=json.loads(path.read_text())
                if fields["sample_frames"]!=1058400 or fields["coded_bytes"]!=2116800:
                    raise ValueError("incomplete resident DFF")
                return {"operation_ns":fields["wall_ns"],"operation_cpu_ns":fields["thread_ns"],
                        "packets":fields["packets"],"sample_frames":fields["sample_frames"]}
            result.append(Job(name,timed,observe,1058400,"sample frame",qualification=qualified,inner_timer=clock))
    return [*result,*dst.jobs(study,products,work)]
