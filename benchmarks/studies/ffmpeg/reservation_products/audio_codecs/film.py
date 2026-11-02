"""Prepare and measure a registered decoder on complete original packet and PCM tapes."""
import json
from pathlib import Path
import struct
import subprocess
import sys

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked, original


HERE=Path(__file__).resolve().parent


def packets(data):
    result=[]
    offset=0
    while offset<len(data):
        size,=struct.unpack_from(">I",data,offset)
        end=offset+4+size
        result.append(data[offset:end])
        offset=end
    return result


def film_command(program, media, spec):
    fmt=spec["format"]
    return [program,"-v","error","-nostdin","-threads","1","-i",media,"-map","0:a:0",
            "-c:a",spec["encoder"],"-f",fmt,"-"]


def build(study,args):
    codec_sdk.build(study,args)
    out=study.output(args.cache)
    media=out/"media"
    media.mkdir(exist_ok=True)
    spec=study.manifest["film"]
    movie=original(args.inputs,"movie",media/spec["file"],{"url":spec["url"],"sha256":spec["movie_sha256"]})
    native=out/"official/native"
    tape=media/"complete.tape"
    subprocess.run([native/"packet-tape",movie,tape],check=True)
    checked(tape,spec["tape_sha256"])
    pcm=media/"complete.pcm"
    with pcm.open("wb") as file:
        subprocess.run(film_command(native/"ffmpeg",movie,spec),stdout=file,check=True)
    checked(pcm,spec["pcm_sha256"])
    frames=packets(tape.read_bytes())
    decoded=pcm.read_bytes()
    for name,shape in spec["shapes"].items():
        start=shape["first"]
        selected=frames[start:start+shape["count"]]
        source=media/(name+".tape")
        source.write_bytes(b"".join(selected))
        size=shape.get("pcm_bytes")
        if size is None:
            ratio=spec["pcm_bytes_per_coded_block"]
            size=sum(len(frame)-4 for frame in selected)*ratio[1]//ratio[0]
        begin=shape.get("pcm_offset",0)
        output=media/(name+".pcm")
        output.write_bytes(decoded[begin:begin+size])
        if "tape_sha256" in shape:
            checked(source,shape["tape_sha256"])
        if "pcm_sha256" in shape:
            checked(output,shape["pcm_sha256"])


def jobs(study,products,work):
    out=study.output(products.cache)
    spec=study.manifest["film"]
    media=out/"media"
    answer=[]
    for origin in ("official","git"):
        programs={role:study.exe(products,origin+"-"+role) for role in ("native",*study.manifest["providers"])}
        for name,shape in spec["shapes"].items():
            for metric in ("resident","instructions"):
                job=f"{origin}-{name}-{metric}"
                if products.requested_jobs and job not in products.requested_jobs:
                    continue
                def commands(mode):
                    return {role:[sys.executable,"-I",HERE/"film_receiver.py",mode,metric,
                                  program.parent,spec["counter_arguments"],str(shape["count"]),str(shape["repeat"]),
                                  media/(name+".tape"),media/(name+".pcm"),work/(job+"-"+role+".callgrind")]
                            for role,program in programs.items()}
                units=shape["count"] * (shape["repeat"] if metric=="resident" else 1)
                answer.append(Job(job,commands("measure"),Path.read_bytes,units,"packet",
                                  qualification=commands("qualify"),inner_timer=lambda p:json.loads(p.read_text())))
        job=origin+"-whole-film"
        if not products.requested_jobs or job in products.requested_jobs:
            cmds={role:film_command(program,media/spec["file"],spec) for role,program in programs.items()}
            def observe(path):
                checked(path,spec["pcm_sha256"])
                return path.read_bytes()
            answer.append(Job(job,cmds,observe,1,"movie",qualification=cmds,discard_timed_stdout=True))
    return answer
