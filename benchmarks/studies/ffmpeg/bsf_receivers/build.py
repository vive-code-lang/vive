#!/usr/bin/env python3
"""Compile the actual FFmpeg BSF receive and its two provider/linkage controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
sys.path.insert(0,str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache
sys.path.insert(0,str(ROOT/"benchmarks/studies/ffmpeg"))
from benchmarks.studies.stdlib.byte_suffix.run import ISSUER, checkout, issuer
from reservation_products.filters.build import sdk, source_tree, make_recipe

PRIOR="28fbc2643a8615a542adc5f984d5a9df1bf4a72d"
SELECTED="76214966ac4566c55145164aafaa5385279377aa"
SELECTIONS={"imx":("stock","prior","composed"),"chomp":("stock","prior","word","quick","selected")}


def run(argv, **options):
    return subprocess.run(list(map(str,argv)),check=True,**options)


def stage(repo, cache):
    for name,pin in (("prior",PRIOR),("selected",SELECTED)):
        checkout(repo,pin,["core/std","core/runtime","ports/ffmpeg/bsf"],cache/"sources"/name)


def core_products(cache, core, composed_core=None):
    products={}
    for name in ("prior","selected","word","quick"):
        src=cache/"sources"/name
        if name in ("word","quick"):
            shutil.copytree(cache/"sources/selected",src,dirs_exist_ok=True)
            shutil.copyfile(HERE/(name+".vive"),src/"core/std/byte_search.vive")
        package=src/"ports/ffmpeg/bsf"
        mod=importlib.util.spec_from_file_location("bsf_provider_"+name,package/"build.py")
        build=importlib.util.module_from_spec(mod)
        mod.loader.exec_module(build)
        dest=cache/"providers"/name
        dest.mkdir(parents=True,exist_ok=True)
        os.environ["VIVE_STDLIB"]=str(src/"core/std")
        build.library(dest,core/".lake/build/bin/nativeC","clang-18",core/"runtime")
        products[name] = (package, dest, core)
    if composed_core:
        source = cache / "sources/composed"
        shutil.copytree(cache / "sources/prior", source, dirs_exist_ok=True)
        run(["git", "apply", HERE / "composed.patch"], cwd=source)
        package = source / "ports/ffmpeg/bsf"
        dest = cache / "providers/composed"
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(products["prior"][1] / "libvive_bsf.a", dest / "libvive_bsf.a")
        env = os.environ | {"VIVE_STDLIB": str(source / "core/std")}
        for name, program in (("bsf_imx_write", "imx.vive"), ("bsf_filter_imx", "custody.vive")):
            source_file = package / program
            trust = ["--trust-foreign-module", source_file] if program == "custody.vive" else []
            with (dest / (name + ".c")).open("wb") as output:
                run([composed_core / ".lake/build/bin/nativeC", "export", source_file,
                     name, "vive_" + name, *trust], env=env, stdout=output)
        products["composed"] = (package, dest, composed_core)
    return products


def compile_member(cc, source, obj, flags, mode):
    options = ["-Xclang", "-disable-llvm-passes", "-emit-llvm"] if mode.startswith("local") else []
    if mode in ("thin", "full"):
        options = ["-flto=" + mode]
    run([cc,*flags,*options,"-c",source,"-o",obj])


def actor_members(kind):
    callback = "chomp" if kind == "chomp" else "imx_dump_header"
    return ["libavcodec/bsf.c", f"libavcodec/bsf/{callback}.c"]


def actor_directory(cache, origin, kind, arm, mode):
    dest = cache/"products"/origin/f"{kind}-{arm}-{mode}"
    patch = cache/"sources"/arm/"ports/ffmpeg/bsf/ffmpeg.patch"
    flags = ["--include=" + name for name in actor_members(kind)]
    probes = [(dest/"overlay", patch, *flags)] if arm != "stock" and patch.is_file() else []
    return source_cache(dest, "registered", probes)


def build_actor(job):
    origin,kind,arm,mode,root,cache,providers=job
    source=source_tree(root)
    checked=arm!="stock"
    package,provider,core=providers[arm if checked else "prior"]
    members=actor_members(kind)
    name=f"{kind}-{arm}-{mode}"
    dest=actor_directory(cache,origin,kind,arm,mode)
    overlay=dest/"overlay"
    for member in members:
        target=overlay/member;target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(source/member,target)
    if checked:
        apply_patch(overlay, package / "ffmpeg.patch", *["--include=" + member for member in members])
    hostflags=["-std=c17","-O3","-fPIC","-DHAVE_AV_CONFIG_H","-D_ISOC11_SOURCE","-D_FILE_OFFSET_BITS=64",
               "-D_LARGEFILE_SOURCE","-DCONFIG_LIBVIVE_BSF="+str(int(checked)),"-I",package,"-I",root,"-I",source,
               "-I",source/"libavcodec","-I",source/"compat/stdbit","-I",source/"compat/dispatch_semaphore"]
    units=[(overlay/m,hostflags) for m in members]
    if checked:
        names=("bsf_filter_chomp","bsf_chomp") if kind=="chomp" else ("bsf_filter_imx","bsf_imx_write")
        units += [(provider/(n+".c"),["-std=c11","-O3","-fPIC","-I",core/"runtime"]) for n in names]
    objects=[]
    for number,(src,flags) in enumerate(units):
        obj=dest/(str(number)+(".bc" if mode.startswith("local") else ".o"))
        compile_member("clang-18",src,obj,flags,mode)
        objects.append(obj)
    expected_provider = "vive_bsf_filter_" + kind
    imports = run(["llvm-nm-18", "--undefined-only", objects[1]], capture_output=True, text=True).stdout
    if any(line.split()[-1] == expected_provider for line in imports.splitlines()) != checked:
        raise ValueError(f"{origin}/{name} callback selected a different provider")
    if mode.startswith("local"):
        joined=dest/"combined.bc";obj=dest/"combined.o"
        run(["llvm-link-18","-o",joined,*objects])
        budget=["-mllvm","-inline-threshold=500"] if mode=="local-500" else []
        run(["clang-18","-O3","-fPIC",*budget,"-c",joined,"-o",obj])
        objects=[obj]
    lib=provider/"libvive_bsf.a"
    link=make_recipe(root,"ffprobe_g","libavformat/libavformat.a"," -o ffprobe_g ")
    link=[arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    link[0]="clang-18"
    clients={"cost":HERE/(kind+"_cost.c"),"probe":HERE/"chomp_probe.c" if kind=="chomp" else package/"imx_probe.c"}
    for label,client in clients.items():
        out=dest/label;client_object=dest/(label+".o")
        run(["clang-18","-O3","-I",root,"-I",source,"-c",client,"-o",client_object])
        command=link.copy();command[command.index("-o")+1]=str(out)
        command[1:1] = ["-fuse-ld=gold"]
        if mode in ("thin", "full"):
            command[1:1] = ["-O3", "-flto=" + mode]
        command[1:1]=list(map(str,[client_object,*objects,*([lib] if checked else [])]))
        run(command,cwd=root)
    observation=run([dest/"probe"],capture_output=True,text=True).stdout.strip()
    (dest/"qualification.json").write_text(json.dumps({"origin":origin,"filter":kind,"arm":arm,"mode":mode,
        "probe":observation,"callback_provider":expected_provider if checked else "stock","target_member_bytes":sum(p.stat().st_size for p in objects)},indent=2)+"\n")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action",choices=("stage","prepare"))
    ap.add_argument("--repo",type=Path,default=ROOT)
    ap.add_argument("--cache",type=Path,required=True)
    ap.add_argument("--core",type=Path,help="historical 2217b9d8 Core")
    ap.add_argument("--r36-core", type=Path, help="prepared 167ae8b2 compiler for the composed IMX provider")
    ap.add_argument("--provider", choices=("stock","prior","word","quick","selected","composed"), action="append")
    ap.add_argument("--lake",default="lake")
    ap.add_argument("--ffmpeg-cache",type=Path,default=Path(os.environ.get("VIVE_FFMPEG_CACHE",ROOT/".research-cache/ffmpeg")))
    ap.add_argument("--git-sdk",type=Path)
    ap.add_argument("--official-sdk",type=Path)
    ap.add_argument("--jobs",type=int,default=4)
    ap.add_argument("--filter",choices=tuple(SELECTIONS),action="append")
    ap.add_argument("--mode",choices=("split","local","local-500","thin","full"),action="append")
    args=ap.parse_args();cache=args.cache.resolve();stage(args.repo,cache)
    if args.action=="stage":return
    core=issuer(args.repo,cache,ISSUER,args.core,args.lake)
    composed_core = None
    if ("imx" in (args.filter or SELECTIONS) and (not args.mode or "split" in args.mode)
            and (not args.provider or "composed" in args.provider)):
        if args.r36_core:
            composed_core = args.r36_core.resolve()
        else:
            from reservation_products.prepare import stage_issuer
            source = stage_issuer(args.repo, cache / "issuers/167ae8b2", "167ae8b2")
            composed_core = source / "core"
            run([args.lake, "build", "nativeC"], cwd=composed_core)
    providers = core_products(cache, core, composed_core)
    options=argparse.Namespace(cache=args.ffmpeg_cache.resolve(),tools={k+"-sdk":v.resolve() for k,v in
        (("git",args.git_sdk),("official",args.official_sdk)) if v},archive=None,cc="clang-18",jobs=args.jobs)
    jobs=[]
    for origin in ("git","official"):
        upstream=sdk(options,origin)
        for kind in args.filter or SELECTIONS:
            modes=("split","local","local-500","thin","full") if kind=="imx" else ("split","local")
            for arm in SELECTIONS[kind]:
                if args.provider and arm not in args.provider:
                    continue
                for mode in modes:
                    if (not args.mode or mode in args.mode) and (arm != "composed" or mode == "split"):
                        jobs.append((origin, kind, arm, mode, upstream, cache, providers))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build_actor,jobs))


if __name__=="__main__":
    main()
