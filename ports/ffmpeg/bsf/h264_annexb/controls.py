"""Relink the real FFmpeg command and public client after single-source changes."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bsf.annexb_controls import archive, registration, relink, actual_config
sys.path.insert(0,str(HERE))
from check import nals, send
from media import paired_decode

MUTATIONS={
    "width":("wire.vive","add length length 1","add length length 0"),
    "prefix":("wire.vive","other: select.eq prefix at 0 4 3","other: set prefix 4"),
    "sei":("wire.vive","sei: eq second 0 -> missing finish","sei: eq second 1 -> missing finish"),
    "flush":("filter.vive","select.eq state parsed 0 0 1","set state 0"),
}


def grade(build, source, core, native, film, work, local=False):
    product=build/"vive"
    config=actual_config(build/"stock"/"ffprobe",film)
    width=(config[4]&3)+1
    base=work/"original"
    base.mkdir(parents=True,exist_ok=True)
    baseline=build/"link/libvive_h264_annexb.a"
    relink(product,HERE/"client.c",baseline,base/"client")
    def cli(tool):
        return subprocess.run([tool,"-v","error","-i",film,"-map","0:v:0","-c:v","copy",
                               "-bsf:v","h264_mp4toannexb","-f","h264","pipe:1"],capture_output=True)
    original=cli(product/"ffmpeg")
    assert original.returncode==0 and original.stdout
    original_wire=base/"original.h264";original_wire.write_bytes(original.stdout)
    controls={}
    for label,(file,old,new) in MUTATIONS.items():
        w=work/label; pkg=w/"src/ports/ffmpeg/bsf/h264_annexb"
        pkg.mkdir(parents=True,exist_ok=True)
        for name in ("build.py","wire.vive","filter.vive","annexb_vive.h","h264_annexb_adapter.h"):
            shutil.copyfile(source/name,pkg/name)
        for shared in ("nal_framing.vive","annexb_build.py"):
            shutil.copyfile(source.parent/shared,pkg.parent/shared)
        std=w/"src/core/std";std.parent.mkdir(exist_ok=True)
        if not std.exists():
            std.symlink_to(source.parents[3]/"core/std",target_is_directory=True)
        path=pkg/file;text=path.read_text()
        assert text.count(old)==1
        path.write_text(text.replace(old,new))
        lib=archive(pkg,w/"link",core,native,"clang-18",local)
        obj=None
        if local:
            obj=w/"registry.o"
            registration(product,w/"link",obj)
        if label in ("width","prefix"):
            relink(product,None,lib,w/"ffmpeg",obj)
            changed=cli(w/"ffmpeg")
            assert original.stdout!=changed.stdout,(label,len(original.stdout),len(changed.stdout))
            row=dict(stock_bytes=len(original.stdout),changed_bytes=len(changed.stdout),status=changed.returncode)
            if label=="prefix":
                wire=w/"changed.h264";wire.write_bytes(changed.stdout)
                decode=lambda path:[product/"ffmpeg","-threads","1","-v","error","-i",path,"-fps_mode","passthrough","-f","rawvideo","pipe:1"]
                row["same_decoded_bytes"],row["decode_status"]=paired_decode([decode(original_wire),decode(wire)],w)
            controls[label]=row
        else:
            relink(product,HERE/"client.c",lib,w/"client",obj)
            if label=="sei":
                ops=[send(nals(width,b"\x06\x00\x80")),"H","X","T","U"]
            else:
                ops=[send(nals(width,b"\x65\x80")),"H","F",send(nals(width,b"\x65\x40")),"H","X","T","U"]
            traces=[subprocess.check_output([exe,config.hex(),*ops],stderr=subprocess.PIPE)
                    for exe in (base/"client",w/"client")]
            assert traces[0]!=traces[1],label
            controls[label]=dict(ops=ops,stock=traces[0].decode(),changed=traces[1].decode())
    for name,proc,old,new in (
            ("abandoned_packet","annexb_filter","release: call release_output out -> discard discard","release: jump discard"),
            ("abandoned_config","annexb_install","abandon: call drop_config item -> failed failed","abandon: jump failed")):
        path=work/(name+".vive")
        text=(source/"filter.vive").read_text()
        assert text.count(old)==1
        path.write_text(text.replace(old,new))
        r=subprocess.run([native,"export",path,proc,"vive_refusal","--trust-foreign-module",path],capture_output=True)
        assert r.returncode!=0 and not r.stdout,(name,r)
        controls[name]=r.stderr.decode()
    return controls


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("build","source","core","film","work"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--local-exports",action="store_true")
    a=p.parse_args()
    core=a.core.resolve()
    results=grade(a.build.resolve(),a.source.resolve(),core,core/".lake/build/bin/nativeC",
                  a.film.resolve(),a.work.resolve(),a.local_exports)
    (a.work/"controls.json").write_text(json.dumps(results,indent=2)+"\n")
    print(list(results))
