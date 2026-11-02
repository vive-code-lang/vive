import json
from pathlib import Path
import subprocess

from model import Job
from reservation_products.audio_codecs import codec_sdk
from reservation_products.audio_codecs.media import checked, original


def command(program, mode, pcm, direction, path):
    head=[program,"-hide_banner","-nostdin","-loglevel","error","-threads","1","-filter_threads","1"]
    if direction=="encode":
        return [*head,"-f","wav","-i",path,"-af","aresample","-threads:a","1","-c:a",mode,"-f",mode,"pipe:1"]
    return [*head,"-f",mode,"-sample_rate","44100","-i",path,"-af","aresample","-threads:a","1",
            "-c:a","pcm_"+pcm,"-f",pcm,"pipe:1"]


def build(study,args):
    codec_sdk.build(study,args)
    out=study.output(args.cache)
    media=out/"media"
    source=original(args.inputs,"wav",media/"luckynight.wav",study.manifest["recording"])
    program=out/"official/native/ffmpeg"
    _,sdk=codec_sdk.stock(study,args,"official")
    packets={}
    for mode,record in study.manifest["modes"].items():
        wire=media/(mode+".wire")
        with wire.open("wb") as f:
            subprocess.run(command(program,mode,record["pcm"],"encode",source),check=True,stdout=f)
        checked(wire,record["encode_sha256"])
        table=subprocess.check_output([sdk/"ffprobe","-v","error","-f",mode,"-sample_rate","44100",
            "-i",wire,"-show_packets","-show_entries","packet=size","-of","csv=p=0"],text=True)
        sizes=[int(row) for row in table.splitlines()]
        if len(sizes)!=410 or sum(sizes)!=wire.stat().st_size:
            raise ValueError(f"{mode}: complete 410-packet oracle differs")
        packets[mode]={"packets":len(sizes),"wire_bytes":sum(sizes),"final_packet_bytes":sizes[-1]}
    (media/"packets.json").write_text(json.dumps(packets,indent=2)+"\n")


def jobs(study,products,work):
    from reservation_products.audio_codecs import issuer_pair
    return issuer_pair.jobs(study,products,work,recorded_jobs)


def recorded_jobs(study,products,work):
    result=[]
    media=study.output(products.cache)/"media"
    for origin in ("official","git"):
        programs={arm:study.exe(products,origin+"-"+arm) for arm in ("native",*study.manifest["providers"])}
        for mode,record in study.manifest["modes"].items():
            for direction in ("encode","decode"):
                source=media/("luckynight.wav" if direction=="encode" else mode+".wire")
                for route in ("file","stdin"):
                    name=f"{origin}-{mode.replace('_','-')}-{direction}-{route}"
                    if products.requested_jobs and name not in products.requested_jobs:
                        continue
                    target=source if route=="file" else "pipe:0"
                    commands={arm:command(program,mode,record["pcm"],direction,target) for arm,program in programs.items()}
                    def observe(path, digest=record[direction+"_sha256"]):
                        checked(path,digest)
                        return path.read_bytes()
                    result.append(Job(name,commands,observe,410,"packet",qualification=commands,
                        stdin_files={arm:source for arm in programs} if route=="stdin" else None,
                        discard_timed_stdout=True))
    return result
