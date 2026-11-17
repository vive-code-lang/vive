"""Rebuild a registered Annex B filter and its real FFmpeg or AVBSF caller after an intervention."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import shlex
import shutil
import subprocess

from upstream.avclient import client_link


def source_tree(work, port, files):
    target = work / "ports/ffmpeg/bsf" / port.name
    target.mkdir(parents=True)
    (work / "core").mkdir()
    (work / "core/std").symlink_to(port.parents[3] / "core/std", target_is_directory=True)
    for name in files:
        shutil.copyfile(port / name, target / name)
    return target


def edit(path, old, new):
    text = path.read_text()
    assert text.count(old) == 1, (path, old)
    path.write_text(text.replace(old, new))


def refuse_abandoned_resources(source, work, native, codec):
    failures = {}
    for label, entry, release in (("header", "install", "discard_header(header) either"),
                                  ("output", "filter", "release_output(out) either")):
        root = work / ("abandoned-" + label)
        port = root / source.name
        port.mkdir(parents=True, exist_ok=True)
        module = port / "filter.vive"
        shutil.copyfile(source / module.name, module)
        family = root / "annexb_filter.vive"
        shutil.copyfile(source.parent / family.name, family)
        edit(family, release, "return")
        result = subprocess.run([native, "export", module, f"{codec}_annexb_{entry}",
                                 "vive_refusal", "--trust-foreign-module", module], capture_output=True)
        assert result.returncode and not result.stdout and "must be vacant" in result.stderr.decode(), (label, result.stderr)
        failures[label] = result.stderr.decode()
    return failures


def archive(source, output, core, native, cc, local=False):
    spec=spec_from_file_location("annexb_build",source/"build.py")
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    module.library(output,core,native,cc,**({"local_exports":True} if local else {}))
    return output/("libvive_"+source.name+".a")


def registration(product, includes, output, codec="h264", *, unit=None):
    from avutil.rational.build import recipe
    stem = unit or codec + "_mp4toannexb"
    src=f"src/libavcodec/bsf/{stem}.c"
    obj=f"libavcodec/bsf/{stem}.o"
    cmd=recipe(product,src,obj," -o "+obj+" ")
    cmd[1:1]=["-I"+str(includes)]
    cmd[cmd.index("-o")+1]=output
    cmd[cmd.index("-MF")+1]=output.with_suffix(".d")
    cmd[cmd.index("-MT")+1]=output
    subprocess.run(cmd,cwd=product,check=True)


def relink(product, source, lib, output, registration=None, codec="h264", *, provider=None):
    if source:
        flags=client_link(product)
        flags[flags.index("ffprobe_g")]=str(output)
        names=["av_new_packet","av_packet_copy_props","av_fast_realloc","av_reallocp"]
        if codec in ("hevc","vvc"):
            names.append("av_grow_packet")
            flags.insert(1,"-DANNEXB_TEST_"+codec.upper())
        flags[1:1]=["-I.","-Isrc",str(source),*["-Wl,--wrap="+n for n in names]]
    else:
        lines=subprocess.check_output(["make","-snW","libavcodec/libavcodec.a","V=1","ffmpeg_g"],cwd=product,text=True).splitlines()
        flags,=[shlex.split(l) for l in lines if " -o ffmpeg_g " in l]
        flags[flags.index("ffmpeg_g")]=str(output)
    if registration:
        flags.insert(flags.index("-lavcodec"),str(registration))
    flags[flags.index("-lvive_" + (provider or codec + "_annexb"))]=str(lib)
    subprocess.run(flags,cwd=product,check=True)


def actual_config(probe, film):
    out=subprocess.check_output([probe,"-v","error","-select_streams","v:0","-show_entries",
                                "stream=extradata","-show_data","-of","json",film])
    raw=json.loads(out)["streams"][0]["extradata"]
    return bytes.fromhex("".join(line.split(": ",1)[1].split("  ",1)[0] for line in raw.splitlines() if line))
