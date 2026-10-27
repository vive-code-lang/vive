"""Rebuild a registered Annex B filter and its real FFmpeg or AVBSF caller after an intervention."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import shlex
import subprocess

from upstream.avclient import client_link


def archive(source, output, core, native, cc, local=False):
    spec=spec_from_file_location("annexb_build",source/"build.py")
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    module.library(output,core,native,cc,**({"local_exports":True} if local else {}))
    return output/("libvive_"+source.name+".a")


def registration(product, includes, output, codec="h264"):
    from avutil.rational.build import recipe
    src=f"src/libavcodec/bsf/{codec}_mp4toannexb.c"
    obj=f"libavcodec/bsf/{codec}_mp4toannexb.o"
    cmd=recipe(product,src,obj," -o "+obj+" ")
    cmd[1:1]=["-I"+str(includes)]
    cmd[cmd.index("-o")+1]=output
    cmd[cmd.index("-MF")+1]=output.with_suffix(".d")
    cmd[cmd.index("-MT")+1]=output
    subprocess.run(cmd,cwd=product,check=True)


def relink(product, source, lib, output, registration=None, codec="h264"):
    if source:
        flags=client_link(product)
        flags[flags.index("ffprobe_g")]=str(output)
        names=["av_new_packet","av_packet_copy_props","av_fast_realloc","av_reallocp"]
        flags[1:1]=["-I.","-Isrc",str(source),*["-Wl,--wrap="+n for n in names]]
    else:
        lines=subprocess.check_output(["make","-snW","libavcodec/libavcodec.a","V=1","ffmpeg_g"],cwd=product,text=True).splitlines()
        flags,=[shlex.split(l) for l in lines if " -o ffmpeg_g " in l]
        flags[flags.index("ffmpeg_g")]=str(output)
    if registration:
        flags.insert(flags.index("-lavcodec"),str(registration))
    flags[flags.index("-lvive_"+codec+"_annexb")]=str(lib)
    subprocess.run(flags,cwd=product,check=True)


def actual_config(probe, film):
    out=subprocess.check_output([probe,"-v","error","-select_streams","v:0","-show_entries",
                                "stream=extradata","-show_data","-of","json",film])
    raw=json.loads(out)["streams"][0]["extradata"]
    return bytes.fromhex("".join(line.split(": ",1)[1].split("  ",1)[0] for line in raw.splitlines() if line))
