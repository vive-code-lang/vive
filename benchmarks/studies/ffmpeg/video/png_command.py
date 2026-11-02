# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Build and clock the original standalone PNG file command from its Git snapshot."""
from pathlib import Path
import os
import random
import resource
import shutil
import subprocess
import sys
import time
import zlib

from host import activity,idle_enough,ticks


def archive_names(root,rev):
    paths=[]
    for directory,suffixes in (("ports/ffmpeg",(".c",".h",".vive")),("core/std",(".vive",))):
        names=subprocess.check_output(["git","-C",root,"ls-tree","--name-only",rev+":"+directory],text=True).splitlines()
        paths.extend(directory+"/"+n for n in names if n.endswith(suffixes) or n=="build.py")
    return paths


def stage(root,base,window,generator,sources,git_file):
    names=archive_names(root,base)
    (sources/base/"files.txt").write_text("\n".join(names)+"\n")
    files={base:names,window:["ports/ffmpeg/"+n for n in ("png.vive","png_file_raster.vive","png_file.c","png_file.h")],
           generator:["ports/ffmpeg/"+n for n in ("png_check.py","png_file_check.py","reference.py","fixtures.py")]}
    for revision,paths in files.items():
        for name in paths:
            dest=sources/revision/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(git_file(revision,name))


def programs(args, work, env):
    root,base,window,generator,windows,git_file=env
    products=(args.programs or work/"standalone").resolve()
    core=args.core or root/"core";native=args.native_c or core/".lake/build/bin/nativeC"
    names=(args.sources/base/"files.txt").read_text().splitlines() if args.sources else archive_names(root,base)
    built={}
    arms=["base","offset","window"]+(["published"] if args.previous_native_c or (products/"published/build/vive-ffmpeg").is_file() else [])
    for arm in arms:
        tree=products/arm;out=tree/"build";exe=out/"vive-ffmpeg"
        if not exe.is_file():
            for name in names:
                dest=tree/name;dest.parent.mkdir(parents=True,exist_ok=True)
                revision=window if arm=="window" and dest.name in ("png.vive","png_file_raster.vive","png_file.c","png_file.h") else base
                dest.write_bytes(git_file(revision,name,args.sources))
            if arm=="offset":
                subprocess.run(["patch","-s","-p1","-i",windows/"offset-control.patch"],cwd=tree,check=True)
            selected_core=(args.previous_core or core) if arm=="published" else core
            selected_native=args.previous_native_c if arm=="published" else native
            runtime=tree/"core/runtime"
            if not runtime.exists():runtime.symlink_to(selected_core.resolve()/"runtime",target_is_directory=True)
            if "import storage" not in (selected_core/"std/byte_io.vive").read_text().splitlines():
                raise ValueError("build the standalone command with the historical PNG Core issuer and runtime, as documented in video/README.md")
            subprocess.run([sys.executable,tree/"ports/ffmpeg/build.py","--native-c",selected_native,"--cc",args.cc,"--out",out],
                           check=True,stdout=sys.stderr)
        built[arm]=exe
    if args.published_cli:
        built["published"]=args.published_cli.resolve()
    return built


def command(args,work,env):
    root,base,window,generator,windows,git_file=env
    from png import load_module
    built=programs(args,work,env)
    if args.profile=="command-build":
        return {"programs":{k:str(v) for k,v in built.items()}}
    default_stock=Path("/tmp/vive-video-products/png-codec/stock/ffmpeg")
    stock=args.stock or Path(os.environ.get("VIVE_VIDEO_PNG_STOCK",str(default_stock)))
    fate=args.fate or Path(os.environ.get("VIVE_VIDEO_PNG_FATE",str(stock.parent/"tests/data/images")))
    if not (fate/"png/01.png").is_file():
        raise FileNotFoundError("pass --fate DIR containing FFmpeg n8.1.1 tests/data/images/png/01.png (fate-lavf-png)")
    exes={"stock":stock.resolve(),**built}
    original=work/"generator";original.mkdir(exist_ok=True)
    for n in ("png_check.py","png_file_check.py","reference.py","fixtures.py"):
        (original/n).write_bytes(git_file(generator,"ports/ffmpeg/"+n,args.sources))
    sys.path.insert(0,str(original))
    check=load_module("png_file_check",original/"png_file_check.py")
    cases=load_module("original_window_commands",windows/"replay.py").matrices(check,exes["stock"],fate)
    files=[]
    for case in cases:
        path=work/(case.name+".png");path.write_bytes(case.data)
        for role,exe in exes.items():
            check.expected_output(exe,role=="stock",case)
        files.append({"name":case.name,"png_bytes":len(case.data),"rgba_bytes":len(case.pixels),
                      "rgba_crc32":f"{zlib.crc32(case.pixels):08x}","samples":[],"groups":[]})
    base_order=list(exes);random.Random(args.seed).shuffle(base_order)
    for case,record in zip(cases,files):
        block=0
        while block<args.rounds:
            rotation=block//2%len(base_order);order=base_order[rotation:]+base_order[:rotation]
            if block%2:order=order[::-1]
            before=ticks(args.siblings);samples=[]
            for rank,role in enumerate(order):
                argv=check.output_args(exes[role],role=="stock",work/(case.name+".png"),"-")
                usage=resource.getrusage(resource.RUSAGE_CHILDREN);start=time.perf_counter_ns()
                subprocess.run(argv,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,check=True)
                wall=time.perf_counter_ns()-start;end=resource.getrusage(resource.RUSAGE_CHILDREN)
                samples.append({"round":block,"rank":rank,"arm":role,"process_wall_ns":wall,
                                "process_cpu_ns":round(1e9*(end.ru_utime-usage.ru_utime+end.ru_stime-usage.ru_stime))})
            busy=activity(before,ticks(args.siblings));accepted=idle_enough(busy,args.sibling_idle_floor)
            record["groups"].append({"round":block,"siblings":busy,"accepted":accepted,"order":order,
                                     "rejected_samples":[] if accepted else samples})
            if accepted:record["samples"].extend(samples);block+=1
            if len(record["groups"])>args.rounds*5+8:raise RuntimeError("sibling remained busy during PNG command")
    return {"programs":{k:str(v) for k,v in exes.items()},"cases":files,
            "boundary":"Each complete original file command starts a process, decodes one PNG and writes RGBA to stdout redirected to the null device.",
            "timed_process_wall_ns":sum(r["process_wall_ns"] for c in files for r in c["samples"])}
