"""Build the FFmpeg products used by the two historical image-row studies."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import shlex
import shutil
import subprocess
import urllib.request


from reservation_products.issued_sdk import configure, export_source, run


def link_command(build, program):
    lines=subprocess.check_output(["make","-snW","fftools/"+program+".o","V=1",program+"_g"],
                                  cwd=build,text=True,stderr=subprocess.DEVNULL).splitlines()
    command,=[shlex.split(line) for line in lines if " -o "+program+"_g " in line]
    return command


def replace_provider(build, target, objects):
    target.parent.mkdir(parents=True,exist_ok=True)
    command=link_command(build,"ffmpeg")
    command[command.index("-o")+1]=str(target)
    command[1:1]=[str(o) for o in objects]
    run(command,cwd=build)


def registered(study, args, upstream, build, target, objects):
    target.parent.mkdir(parents=True,exist_ok=True)
    command=link_command(build,"ffprobe")
    command=[arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
    command[command.index("-o")+1]=str(target)
    obj=target.with_suffix(".o")
    run([args.cc,"-std=c11","-O3","-I",build,"-I",upstream,"-c",study.directory/"controls/registered.c","-o",obj])
    command[1:1]=[str(obj),*[str(o) for o in objects]]
    run(command,cwd=build)


def dpx(study, args):
    source=study.source(args.sources,"checked")
    out=study.output(args.cache)
    exporter=Path(__file__).with_name("export_rows.py")
    provider=export_source(study,args,"dpx",source,"dpx",script=exporter)
    previous=export_source(study,args,"previous-rows",source,"previous-rows",script=exporter,
                           extra=[study.source(args.sources,"previous")])
    sdk=[(o,arm) for o in ("official","git") for arm in ("repaired","checked")]
    with ThreadPoolExecutor(max_workers=min(len(sdk),args.jobs)) as pool:
        list(pool.map(lambda pair:configure(study,args,source,*pair,provider,max(1,args.jobs//len(sdk))),sdk))
    for origin in ("official","git"):
        replace_provider(out/origin/"checked",out/origin/"previous/ffmpeg",
                         [previous/"dpx_pack_row.o",previous/"dpx_unpack_row.o"])


def fits(study, args):
    source=study.source(args.sources,"candidate")
    out=study.output(args.cache)
    controls=study.directory/"controls"
    exporter=Path(__file__).with_name("export_rows.py")
    providers={"candidate":export_source(study,args,"candidate",source,"fits")}
    for arm in ("r56","fixed"):
        providers[arm]=export_source(study,args,arm,source,arm,script=exporter,
                                     extra=[study.source(args.sources,"previous"),study.directory/"controls/fixed.vive"])
    sdk=[(o,arm) for o in ("official","git") for arm in ("stock","r56")]
    with ThreadPoolExecutor(max_workers=min(len(sdk),args.jobs)) as pool:
        list(pool.map(lambda pair:configure(study,args,source,*pair,providers["r56"],max(1,args.jobs//len(sdk))),sdk))
    compiler=subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0]
    scalar_flags=["-fno-vectorize","-fno-slp-vectorize"] if "clang" in compiler.lower() else ["-fno-tree-vectorize","-fno-tree-slp-vectorize"]
    cflags=[args.cc,"-std=c11","-O3","-fno-math-errno","-ffp-contract=off",*scalar_flags]
    row=out/"row";row.mkdir(exist_ok=True)
    run([*cflags,"-c",controls/"scalar.c","-o",row/"scalar.o"])
    run([*cflags,"-DFITS_INTERPOSE","-c",controls/"scalar.c","-o",row/"wrap.o"])
    run([args.cc,"-c",controls/"quad.S","-o",row/"quad.o"])
    run([args.cc,"-std=c11","-O3","-fno-math-errno","-I",source/"core/runtime","-I",source/"ports/ffmpeg/fits",
         "-c",controls/"quad-runtime.c","-o",row/"quad-runtime.o"])
    direct={"scalar":[providers["r56"]/"libvive_fits.a"],"r56":[providers["r56"]/"libvive_fits.a"],
            "fixed":[controls/"fixed.c",providers["fixed"]/"libvive_fixed.a"],
            "quad":[row/"quad.o",row/"quad-runtime.o"],"candidate":[providers["candidate"]/"libvive_fits.a"]}
    for arm,objects in direct.items():
        run([*cflags,"-I",providers["r56"]/"include",controls/"kernel.c",row/"scalar.o",*objects,"-lm","-o",row/arm])
    substitutions={"matched-c":[row/"wrap.o","-Wl,--wrap=vive_fits_decode_row"],"candidate":[providers["candidate"]/"fits_decode_row.o"]}
    for origin in ("official","git"):
        for arm in ("stock","r56","matched-c","candidate"):
            original=arm if arm in ("stock","r56") else "r56"
            build=out/origin/original
            objects=substitutions.get(arm,[])
            if objects:
                replace_provider(build,out/origin/arm/"ffmpeg",objects)
            registered(study,args,out/"upstream"/origin/original,build,out/origin/arm/"registered",objects)
    sample=args.inputs.get("x0cj",out/"samples/x0cj010ct_d0h.fit")
    if not sample.exists():
        sample.parent.mkdir(parents=True,exist_ok=True)
        urllib.request.urlretrieve(study.manifest["sample"]["url"],sample)
    (out/"inputs.json").write_text(json.dumps({"x0cj":str(sample.resolve())})+"\n")
