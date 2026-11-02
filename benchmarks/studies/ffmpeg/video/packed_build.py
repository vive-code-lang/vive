#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Relink the stock ExtractPlanes and AlphaExtract registrations to the archived checked row."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import packed_r20

ROOT=HERE.parents[3]
PARENT="d55f078423b121121dad9055ffafced5c793c565"
EXPANDED="d0dc43a132237f5e4e5fdbc09028576dcf06d705"
FINAL="2aac4550ca338d91d7e4d24c40473aa6f55547e5"
SNAPSHOT="c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
COHORT="2850ab0bd2615e3a9698b2d3042686fa9da6ba8e"
FLAGS=packed_r20.FLAGS


def stage(path):
    path.mkdir(parents=True,exist_ok=True)
    for name in ("cohort.json","products.json"):
        (path/name).write_bytes(subprocess.check_output(["git","-C",ROOT,"show",f"{COHORT}:core/bench/packed-lanes/results/{name}"]))
    row=subprocess.check_output(["git","-C",ROOT,"show",f"{SNAPSHOT}:core/bench/packed-lanes/packed-row.vive"],text=True)
    original=row.replace("import ../../std/byte_ranges.vive","import ../../../../core/std/byte_ranges.vive")
    (path/"alternate-map.vive").write_text(original)
    packed_r20.stage(ROOT,path/"r20",SNAPSHOT)


def command(argv,cwd=None):
    subprocess.run(argv,cwd=cwd,check=True)


def make_line(build,target,dependency,fragment):
    text=subprocess.check_output(["make","-snW",dependency,"V=1",target],cwd=build,text=True)
    [line]=[shlex.split(s) for s in text.splitlines() if fragment in s]
    return line


def sizes(file):
    entries=subprocess.check_output(["size","-A","-d",file],text=True).splitlines()
    text=sum(int(s.split()[1]) for s in entries if s.split() and s.split()[0]==".text")
    return {"file_bytes":file.stat().st_size,"text_bytes":text}


def output_name(argv,dest):
    argv[argv.index("-o")+1]=str(dest)
    return argv


def emit(issuer,source,name,out):
    with out.open("wb") as stream:
        subprocess.run([issuer/".lake/build/bin/nativeC","export",source,name,"vive_"+name],stdout=stream,check=True)


def hints(code,options):
    needle="for (size_t i = 0; i < last; ++i) out[i] = lane[i *"
    if code.count(needle)!=3:
        raise ValueError("expected the three checked packed-word prefixes from the expanded issuer")
    return code.replace(needle,"#pragma clang loop "+" ".join(x+"(disable)" for x in options)+"\n"+needle)


def qualify_row(cc,directory):
    obj=directory/"extract_packed.o";library=directory/"row.so"
    command([cc,"-shared",obj,"-o",library])
    call=ctypes.CDLL(str(library)).vive_extract_packed
    call.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t,*([ctypes.c_uint64]*4)]
    call.restype=ctypes.c_bool
    src=(ctypes.c_ubyte*16)(*range(16))
    for readable,writable,complete in ((16,4,True),(15,4,False),(16,3,False)):
        dst=(ctypes.c_ubyte*12)(*([0xa6]*12))
        result=call(src,readable,ctypes.byref(dst,4),writable,4,4,1,3)
        expected=bytes([0xa6]*4+[3,7,11]+([15] if complete else [0xa6])+[0xa6]*4)
        if result!=complete or bytes(dst)!=expected:
            raise ValueError(f"checked row result or refusal prefix differs in {directory}")
    return {"full_rows":1,"short_input_prefix":1,"short_output_prefix":1}


def link_products(build,link,row,driver,checker,dest):
    dest.mkdir(parents=True,exist_ok=True)
    argv=list(link)
    if row is not None:
        if "-lvive_extractplanes" not in argv:
            raise ValueError("configured R20 FFmpeg link omitted the checked ExtractPlanes archive")
        argv=[str(row) if arg=="-lvive_extractplanes" else arg for arg in argv]
    command(output_name(argv.copy(),dest/"ffmpeg"),build)
    resident=[a for a in argv if not (a.startswith("fftools/") and a.endswith(".o"))]
    resident.insert(1,str(driver))
    command(output_name(resident.copy(),dest/"resident"),build)
    resident[resident.index(str(driver))]=str(checker)
    command(output_name(resident,dest/"qualify-resident"),build)
    return {"ffmpeg":sizes(dest/"ffmpeg"),"resident":sizes(dest/"resident")}


def build(a):
    cache=a.cache;source=a.ffmpeg_source;build=cache/"stock-r20"
    build.mkdir(parents=True,exist_ok=True)
    if not (build/"ffmpeg").is_file():
        command([source/"configure",*FLAGS,"--cc="+a.cc],build)
        command(["make",f"-j{a.jobs}","ffmpeg"],build)
    if not (a.sources/"r20").is_dir():
        stage(a.sources)
    native=cache/"native";native.mkdir(exist_ok=True)
    link=make_line(build,"ffmpeg_g","libavfilter/libavfilter.a"," -o ffmpeg_g ")
    original_source=a.sources/"r20"
    port_source=original_source/"ports/ffmpeg/avfilter/extractplanes"
    driver=cache/"resident.o";checker=cache/"qualify-resident.o"
    for unit, destination in ((port_source/"resident.c",driver),(HERE/"packed_resident.c",checker)):
        command([a.cc,"-std=c11","-O2","-I",build,"-I",source,"-c",unit,"-o",destination])
    native_sizes=link_products(build,link,None,driver,checker,native)
    original_archive=packed_r20.provider(original_source,a.provider_core,a.cc,cache/"r20-provider")
    checked_source=cache/"checked-source"
    checked=cache/"checked-r20";checked.mkdir(exist_ok=True)
    if not (checked_source/"configure").is_file():
        shutil.copytree(source,checked_source,symlinks=True)
        command(["git","apply",port_source/"ffmpeg.patch"],checked_source)
    if not (checked/"ffmpeg").is_file():
        command([checked_source/"configure",*FLAGS,"--cc="+a.cc,"--enable-libvive-extractplanes",
                 "--extra-cflags=-I"+str(original_archive.parent),
                 "--extra-ldflags=-L"+str(original_archive.parent)],checked)
        command(["make",f"-j{a.jobs}","ffmpeg"],checked)
    checked_link=make_line(checked,"ffmpeg_g","libavfilter/libavfilter.a"," -o ffmpeg_g ")

    layout=cache/"source-layout"
    port=layout/"ports/ffmpeg/avfilter/extractplanes";port.mkdir(parents=True,exist_ok=True)
    (layout/"core").mkdir(exist_ok=True)
    std=layout/"core/std"
    if not std.exists():std.symlink_to(original_source/"core/std",target_is_directory=True)
    alt=port/"rows.vive";alt.write_bytes((a.sources/"alternate-map.vive").read_bytes())
    shipping=port/"shipping.vive";shutil.copyfile(port_source/"rows.vive",shipping)
    emitted=cache/"emitted";emitted.mkdir(exist_ok=True)
    issuers={"base":a.parent,"expanded":a.expanded,"final":a.final}
    for key,issuer in issuers.items():emit(issuer,alt,"extract_packed",emitted/(key+".c"))
    emit(a.parent,shipping,"extract_packed",emitted/"shipping-base.c")
    emit(a.final,shipping,"extract_packed",emitted/"shipping-final.c")
    expanded=(emitted/"expanded.c").read_text()
    for name,opts in {"compact":["unroll","interleave","vectorize"],"unroll":["unroll"],
                      "interleave":["interleave"],"vectorize":["vectorize"],"unroll-interleave":["unroll","interleave"]}.items():
        (emitted/(name+".c")).write_text(hints(expanded,opts))
    compiled={}
    for cc in (a.cc,a.gcc):
        for option in ("-O2","-Os","-Oz"):
            roles=["base","expanded","final"]
            if cc==a.cc:roles+=["compact"]
            if cc==a.cc and option=="-O2":
                roles+=["unroll","interleave","vectorize","unroll-interleave","shipping-base","shipping-final"]
            for role in roles:
                directory=cache/"sizes"/Path(cc).name/option[1:]/role;directory.mkdir(parents=True,exist_ok=True)
                packed=directory/"extract_packed.o"
                opts=[cc,"-std=c11","-fPIC",option,"-I",a.parent/"runtime","-c"]
                row_c=directory/"extract_packed.c"
                shutil.copyfile(emitted/(role+".c"),row_c)
                command([*opts,row_c,"-o",packed])
                archive=directory/"libvive_extractplanes.a";shutil.copyfile(original_archive,archive)
                command(["ar","rcs",archive,packed])
                result={"row_object":sizes(packed),"row_archive_bytes":archive.stat().st_size,
                        "emitted_c_bytes":(emitted/(role+".c")).stat().st_size}
                result["row_checks"]=qualify_row(cc,directory)
                if role in ("base","expanded","final","compact","shipping-base","shipping-final"):
                    result.update(link_products(checked,checked_link,archive,driver,checker,directory))
                compiled[f"{Path(cc).name}/{option}/{role}"]=result
    for name,role in (("base","base"),("selected","expanded"),("compact","compact"),
                      ("shipping-base","shipping-base"),("shipping-final","shipping-final")):
        dest=cache/name
        if not dest.exists():dest.symlink_to(cache/"sizes"/Path(a.cc).name/"O2"/role,target_is_directory=True)
    equality={}
    for cc in (a.cc,a.gcc):
        for option in ("O2","Os","Oz"):
            folder=cache/"sizes"/Path(cc).name/option
            reference="expanded" if option=="O2" else "base"
            equality[f"{Path(cc).name}/{option}/final-vs-{reference}"]={
                n:(folder/"final"/n).read_bytes()==(folder/reference/n).read_bytes()
                for n in ("extract_packed.o","libvive_extractplanes.a","ffmpeg","resident")}
    folder=cache/"sizes"/Path(a.cc).name/"O2"
    equality["clang/O2/loop-hints"]={n:{
        "equals_selected":(folder/n/"extract_packed.o").read_bytes()==(folder/"expanded/extract_packed.o").read_bytes(),
        "equals_compact":(folder/n/"extract_packed.o").read_bytes()==(folder/"compact/extract_packed.o").read_bytes()}
        for n in ("unroll","interleave","vectorize","unroll-interleave")}
    equality["scalar_control"]={
        "generated_C":(emitted/"shipping-base.c").read_bytes()==(emitted/"shipping-final.c").read_bytes(),
        **{n:(folder/"shipping-base"/n).read_bytes()==(folder/"shipping-final"/n).read_bytes()
           for n in ("extract_packed.o","libvive_extractplanes.a","ffmpeg","resident")}}
    (cache/"products.json").write_text(json.dumps({"source_revisions":{"parent":PARENT,"expanded":EXPANDED,"final":FINAL,"registered":packed_r20.R20,"alternate":packed_r20.ALTERNATE},
        "ffmpeg":"239f2c733de417201d7ad3b3b8b0d9b63285b2b1","port":"original 918b registration and resident loop on n8.1.1, with three-output RGB graph selection",
        "alternate_bytes":alt.stat().st_size,"scalar_control_source":"918b011b:ports/ffmpeg/avfilter/extractplanes/rows.vive",
        "clang":subprocess.check_output([a.cc,"--version"],text=True).splitlines()[0],
        "gcc":subprocess.check_output([a.gcc,"--version"],text=True).splitlines()[0],
        "configure":FLAGS,"native":native_sizes,"controls":compiled,"equal_products":equality},indent=2)+"\n")


def inspect_products(cache,cc,gcc):
    recipe=json.loads((cache/"products.json").read_text())
    current={}
    for key,prior in recipe["controls"].items():
        compiler,flag,role=key.split("/")
        directory=cache/"sizes"/compiler/flag[1:]/role
        result={"row_object":sizes(directory/"extract_packed.o"),
                "row_archive_bytes":(directory/"libvive_extractplanes.a").stat().st_size,
                "emitted_c_bytes":(directory/"extract_packed.c").stat().st_size,
                "row_checks":qualify_row(cc if compiler==Path(cc).name else gcc,directory)}
        for n in ("ffmpeg","resident"):
            if n in prior:result[n]=sizes(directory/n)
        if any(result[k]!=prior[k] for k in result if k!="row_checks"):
            raise ValueError(f"compiled product sizes changed since preparation: {key}")
        current[key]=result
    return {**recipe,"controls":current,
            "native":{n:sizes(cache/"native"/n) for n in ("ffmpeg","resident")}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("stage","build","sizes"))
    p.add_argument("--sources",type=Path)
    p.add_argument("--cache",type=Path,default=Path(os.environ.get("VIVE_VIDEO_PACKED","/tmp/vive-video-products/packed")))
    p.add_argument("--output",type=Path)
    p.add_argument("--ffmpeg-source",type=Path)
    for role in ("parent","expanded","final","provider-core"):
        p.add_argument("--"+role,type=Path,help="matching historical Core source/runtime and nativeC build")
    p.add_argument("--cc",default="clang")
    p.add_argument("--gcc",default="gcc")
    p.add_argument("--jobs",type=int,default=4)
    a=p.parse_args();a.cache=a.cache.resolve();a.sources=(a.sources or a.cache/"sources").resolve()
    if a.mode=="sizes":
        data=json.dumps(inspect_products(a.cache,a.cc,a.gcc),indent=2)+"\n"
        if a.output:a.output.write_text(data)
        else:print(data,end="")
        return
    if a.mode=="stage":stage(a.sources);return
    for name in ("cache","ffmpeg_source","parent","expanded","final","provider_core"):
        value=getattr(a,name)
        if value is None:p.error("build requires --"+name.replace("_","-"))
        setattr(a,name,value.resolve())
    build(a)

if __name__=="__main__":main()
