"""Relink the real PCM callbacks with isolated changes to their checked source."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from pcm.codec.build import SAN, library
from pcm.codec.check import client, run

CHANGES={
    "rate": ("mul bitrate octets 8","mul bitrate octets 4"),
    "swap": ("xor swap input_big output_big","set swap 0"),
    "planes": ("locals handle:word result?:word\n  unpack item handle\n  call transfer handle index",
               "locals handle:word result?:word repeat:word\n  unpack item handle\n  set repeat 0\n  call transfer handle repeat"),
    "conversion": ("call byte_copy src dst written ?","lt swap 0 ?\n  call byte_copy src dst written ?"),
}


def variant(work, name, native, runtime, cc, san):
    text=(HERE/"codec.vive").read_text()
    old,new=CHANGES[name]
    assert text.count(old)==1
    path=work/"codec.vive"
    path.write_text(relocate(text.replace(old,new),work))
    return library(work,native,runtime,cc,SAN if san else (),path)


def relocate(source, work):
    lines=source.splitlines(keepends=True)
    for i,line in enumerate(lines):
        if line.startswith("import ."):
            path=(HERE/line.split()[1]).resolve()
            lines[i]="import "+os.path.relpath(path,work)+"\n"
    return "".join(lines)


def relink(build, archive, out):
    lines=subprocess.check_output(["make","-snW","libavcodec/libavcodec.a","V=1","ffmpeg_g"],cwd=build,text=True).splitlines()
    cmd,=[shlex.split(line) for line in lines if " -o ffmpeg_g " in line]
    cmd[cmd.index("ffmpeg_g")]=str(out)
    cmd[cmd.index("-lvive_pcm_codec")]=str(archive)
    subprocess.run(cmd,cwd=build,check=True)


def check(a):
    root=a.build.resolve(); work=a.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    base=client(root/"vive",work/"life",HERE/"lifetime.c")
    outputs={}
    media=work/"stereo.s16le"
    media.write_bytes(bytes(range(256))*64)
    for name in CHANGES:
        top=work/name; top.mkdir(exist_ok=True)
        archive=variant(top,name,a.native.resolve(),a.runtime.resolve(),a.cc,a.sanitize)
        changed=client(root/"vive",top/"life",HERE/"lifetime.c",archive)
        codec="pcm_s16be" if name=="swap" else "pcm_s16le_planar" if name=="planes" else "pcm_s16le"
        args=["encode",codec,"2","44100","0","0"]
        original,altered=[run([p,*args]) for p in (base,changed)]
        if name=="rate":
            assert original.stdout==altered.stdout
            old,new=[int(t.stderr.splitlines()[0].split()[4]) for t in (original,altered)]
            assert old==1411200 and new==705600
            outputs[name]={"stock_bitrate":old,"changed_bitrate":new}
        elif name=="conversion":
            assert original.stdout and not altered.stdout
            events=altered.stderr.decode().splitlines()
            assert events[-1].startswith("released ") and events[-1]!="released 0 0"
            assert events[-1].split()[1]==events[-1].split()[2]
            outputs[name]={"original_bytes":len(original.stdout),"changed_events":events}
        else:
            assert original.stdout!=altered.stdout and len(original.stdout)==len(altered.stdout)
            relink(root/"vive",archive,top/"ffmpeg")
            fmt="s16be" if name=="swap" else "nut"
            opts=["-v","error","-f","s16le","-ar","44100","-ac","2","-i",media,
                  "-map","0:a","-c:a",codec,"-fflags","+bitexact","-f",fmt,"pipe:1"]
            old,new=[run([app,*opts]).stdout for app in (root/"vive/ffmpeg",top/"ffmpeg")]
            assert len(old)==len(new) and old!=new
            outputs[name]={"output_bytes":len(old),"changed_public_bytes":sum(x!=y for x,y in zip(old,new))}
    source=(HERE/"codec.vive").read_text().replace("call deliver item -> success success","jump success")
    abandoned=work/"abandoned.vive"; abandoned.write_text(relocate(source,work))
    refused=subprocess.run([a.native,"export",abandoned,"pcm_codec_frame","vive_pcm_codec_frame",
                            "--trust-foreign-module",abandoned],capture_output=True,text=True)
    assert refused.returncode and "'item' must be vacant" in refused.stderr,refused.stderr
    outputs["abandoned"]=refused.stderr.strip().split(": ",1)[-1]
    return outputs


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("build","work","report","native","runtime"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--cc",default="cc");p.add_argument("--sanitize",action="store_true")
    args=p.parse_args();results=check(args)
    args.report.write_text(json.dumps(results,indent=2)+"\n");print(results)
