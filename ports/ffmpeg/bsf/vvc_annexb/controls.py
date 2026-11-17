"""Relink original FFmpeg and AVBSF callers after single VVC source changes."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf.annexb_controls import actual_config, archive, registration, relink, refuse_abandoned_resources
from bsf.vvc_annexb.check import send, unit, units, vvcc

CHANGES={
    "length_width":("wire.vive","length = (header >> 1 & 3) +% 1","length = (header >> 1 & 3)"),
    "start_code":("../nal_framing.vive","dst.u32be[0] = 1","dst.u32be[0] = 2"),
    "irap_presence":("wire.vive","present:\n    return 1","present:\n    return 0"),
    "aud_before_picture_header":("wire.vive","kind != 20 else grow","kind != 19 else grow"),
    "dci_implicit_count":("wire.vive","guard kind == 13 else normal","goto normal"),
    "sublayer_presence":("wire.vive","skip(src, edit pos, 1)?","skip(src, edit pos, 2)?"),
}


def replace(path,old,new):
    s=path.read_text();assert s.count(old)==1,(path,old)
    return s.replace(old,new)


def grade(build,source,core,movie,work,local):
    native=core/".lake/build/bin/nativeC";product=build/"vive";config=actual_config(build/"stock/ffprobe",movie)
    width=((config[0]>>1)&3)+1
    client=HERE.parent/"h264_annexb/client.c";original=work/"original";original.mkdir(parents=True,exist_ok=True)
    relink(product,client,build/"link/libvive_vvc_annexb.a",original/"client",codec="vvc")
    def cli(exe):return subprocess.run([exe,"-v","error","-i",movie,"-map","0:v:0","-c:v","copy","-bsf:v","vvc_mp4toannexb","-f","vvc","pipe:1"],capture_output=True)
    baseline=cli(product/"ffmpeg");assert not baseline.returncode and baseline.stdout
    results={}
    for label,(name,old,new) in CHANGES.items():
        w=work/label;pkg=w/"src/ports/ffmpeg/bsf/vvc_annexb";pkg.mkdir(parents=True,exist_ok=True)
        for item in ("build.py","wire.vive","filter.vive","vvc_annexb_adapter.h","vvc_annexb_vive.h"):
            shutil.copy(source/item,pkg/item)
        for item in ("nal_framing.vive","annexb_build.py","annexb_filter.vive"):shutil.copy(source.parent/item,pkg.parent/item)
        std=w/"src/core/std";std.parent.mkdir(exist_ok=True)
        if not std.exists():std.symlink_to(source.parents[3]/"core/std",target_is_directory=True)
        (pkg/name).write_text(replace(pkg/name,old,new))
        lib=archive(pkg,w/"link",core,native,"clang-18",local);reg=None
        if local:
            reg=w/"registry.o";registration(product,w/"link",reg,"vvc")
        if label in ("length_width","start_code","irap_presence"):
            relink(product,None,lib,w/"ffmpeg",reg,"vvc");actual=cli(w/"ffmpeg")
            assert baseline.stdout!=actual.stdout,label
            off=next((i for i,(a,b) in enumerate(zip(baseline.stdout,actual.stdout)) if a!=b),min(len(baseline.stdout),len(actual.stdout)))
            results[label]=dict(stock_bytes=len(baseline.stdout),changed_bytes=len(actual.stdout),first_difference=off,status=actual.returncode)
        else:
            relink(product,client,lib,w/"client",reg,"vvc");cfg=config;length=width
            if label!="aud_before_picture_header":
                length=3;cfg=vvcc(length,[(13,[unit(13,b"DCI")]),(15,[unit(15,b"SPS")])],(3,4,0xff,1))
            ops=[send(units(length,[unit(20,b"AUD"),unit(20),unit(19,b"PH"),unit(7,b"IDR")])),"H","X","T","U"]
            logs=[subprocess.run([exe,cfg.hex(),*ops],capture_output=True,check=True).stdout for exe in (original/"client",w/"client")]
            assert logs[0]!=logs[1],label
            results[label]=dict(stock=logs[0].decode(),changed=logs[1].decode())
    failures = refuse_abandoned_resources(source, work, native, "vvc")
    results.update({f"unreleased_{kind}": message for kind, message in failures.items()})
    return results


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("build","source","core","film","work"):p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--local-exports",action="store_true");a=p.parse_args();r=grade(a.build.resolve(),a.source.resolve(),a.core.resolve(),a.film.resolve(),a.work.resolve(),a.local_exports)
    (a.work/"controls.json").write_text(json.dumps(r,indent=2)+"\n");print(*r)
