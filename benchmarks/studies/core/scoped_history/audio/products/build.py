"""Link the original registered FFmpeg API driver and checked FIR call boundary."""
from pathlib import Path
import re
import shutil

from scoped_audio import HERE, HISTORICAL, unified_application, export, run, dump

SOURCES = HERE/"sources"
ALIAS = '\nextern __typeof__(vive_swr_fir_integer) vive_port_entry __attribute__((alias("vive_swr_fir_integer")));\n'
ROOTS = {"integer":"swr_fir_integer", "fir":"swr_fir_s16", "point":"swr_point"}


def patched_objects(sdk, src, out):
    overlay = out/"patched"
    overlay.mkdir(parents=True,exist_ok=True)
    patch = (SOURCES/"ffmpeg.patch").read_text()
    for name in re.findall(r'^\+\+\+ b/(.+)$',patch,re.M):
        target = overlay/name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(src/name,target)
    run(["patch","-s","-p1","-i",SOURCES/"ffmpeg.patch"],cwd=overlay)
    objects=[]
    for name in ("resample","swresample"):
        obj=out/(name+".o")
        run(["clang","-O3","-std=c17","-fPIC","-pthread","-D_ISOC11_SOURCE","-D_FILE_OFFSET_BITS=64",
             "-D_POSIX_C_SOURCE=200112","-D_XOPEN_SOURCE=600","-DCONFIG_LIBVIVE_SWR=1",
             "-I",SOURCES,"-I",sdk,"-I",src,"-I",src/"libswresample","-c",overlay/"libswresample"/(name+".c"),"-o",obj])
        objects.append(obj)
    return objects


def frozen_sources(app, cores, out):
    families={}
    for role,core in cores.items():
        stage=out/"generated"/role
        stage.mkdir(parents=True,exist_ok=True)
        adapted=app if role=="before" else unified_application(app,out)
        for module,root in ROOTS.items():
            body=export(core/".lake/build/bin/nativeC",adapted/"ports/ffmpeg/swresample"/(module+".vive"),
                        root,"vive_"+root,adapted/"core/std")
            (stage/(root+".c")).write_text(body+(ALIAS if module=="integer" else ""))
        families[role]=(stage,core/"runtime")
    return families


def historical_fir_sources(app, compilers, out):
    """Split the affine issuer's actual checked output at the original common worker ABI."""
    stage = out / "historical"
    stage.mkdir(exist_ok=True)
    sources = app / "ports/ffmpeg/swresample"
    std = app / "core/std"
    old = export(compilers["pre-affine"], sources / "integer.vive", "swr_fir_integer", "vive_port_entry", std)
    (stage / "parent.c").write_text(old)
    for module, name in ROOTS.items():
        text = export(compilers["affine"], sources / (module + ".vive"), name, "vive_" + name, std)
        (stage / (name + ".c")).write_text(text)
    text = (stage / "swr_fir_integer.c").read_text()
    split = text.index("\nbool vive_swr_fir_integer(")
    worker = "static inline bool vv_p_0("
    external = '__attribute__((visibility("hidden"))) bool control_fir('
    declaration = next(line for line in text.splitlines() if line.startswith(worker)).replace(worker, external)
    alias = ALIAS.removeprefix("\n")
    (stage / "vive-worker.c").write_text(text[:split].replace(worker, external))
    (stage / "wrapper.c").write_text('#include "values.h"\n' + declaration + "\n" + text[split:].replace("vv_p_0(", "control_fir(") + alias)
    (stage / "production.c").write_text(text + alias)
    return stage


def providers(out, frozen, opt, original, runtime_headers):
    folder=out/opt
    folder.mkdir(exist_ok=True)
    flags=["-"+opt,"-march=x86-64","-fPIC"]
    def object(source, name, runtime=runtime_headers):
        dest=folder/(name+".o")
        run(["clang","-std=c11",*flags,"-I",runtime,"-c",source,"-o",dest])
        return dest
    wrapper=object(original/"wrapper.c","wrapper")
    cpp=folder/"cpp.o"
    run(["clang++","-std=c++20",*flags,"-c",SOURCES/"fir.cc","-o",cpp])
    rust=folder/"fir.a"
    run(["rustc","--edition=2021","--crate-type=staticlib","-C","target-cpu=x86-64","-C","panic=abort",
         "-C","overflow-checks=off","-C","opt-level="+opt[1:],"-C","codegen-units=1","-C","relocation-model=pic",
         SOURCES/"fir.rs","-o",rust])
    parent=folder/"parent.c"
    parent.write_text((original/"parent.c").read_text().replace("vive_port_entry","vive_swr_fir_integer")+ALIAS)
    members={"parent":[object(parent,"parent")],"production":[object(original/"production.c","production")],
             "vive":[wrapper,object(original/"vive-worker.c","vive-worker")],"cpp":[wrapper,cpp],"rust":[wrapper,rust]}
    helpers=[object(original/(name+".c"),name)for name in ("swr_fir_s16","swr_point")]
    stream_members={role:objs+helpers for role,objs in members.items()}
    for role,(stage,runtime) in frozen.items():
        root=object(stage/"swr_fir_integer.c",role+"-fir",runtime)
        members[role]=[root]
        stream_members[role]=[root,*[object(stage/(name+".c"),role+"-"+name,runtime)for name in ("swr_fir_s16","swr_point")]]
    for role,objects in members.items():
        run(["clang","-shared","-Wl,-z,defs","-Wl,--exclude-libs,ALL",*objects,"-pthread","-lm","-ldl","-o",folder/(role+".so")])
    shutil.copyfile(folder/"production.so",folder/"null.so")
    return stream_members


def build(sdk, src, app, cores, compilers, out):
    out.mkdir(parents=True,exist_ok=True)
    patched=patched_objects(sdk,src,out)
    frozen=frozen_sources(app,cores,out)
    original = historical_fir_sources(app, compilers, out)
    runtime = compilers["affine"].parent / "runtime"
    run(["clang","-O2",SOURCES/"direct.c","-ldl","-o",out/"direct"])
    providers(out, frozen, "O2", original, runtime)
    members=providers(out, frozen, "O3", original, runtime)
    libraries=[sdk/"libswresample/libswresample.a",sdk/"libavutil/libavutil.a","-pthread","-lm","-ldl"]
    for count in (2048,48000):
        folder=out/f"stream-{count}"
        folder.mkdir(exist_ok=True)
        host=folder/"host.o"
        run(["clang","-O2","-DINPUT_FRAMES="+str(count),"-I",sdk,"-I",src,"-c",SOURCES/"stream.c","-o",host])
        run(["clang",host,*libraries,"-o",folder/"stock"])
        for role,objects in members.items():
            run(["clang",host,*patched,*objects,*libraries,"-Wl,--exclude-libs,ALL","-o",folder/role])
        shutil.copy2(folder/"production",folder/"null")
    dump(out/"build.json",{"historical_roles":list(HISTORICAL)+["stock"],"frozen_roles":list(cores),
                           "compilers":{name:str(core)for name,core in cores.items()},
                           "historical_runtime":str(runtime), "sdk":str(sdk),"application":str(app)})


def observed(build_dir):
    """Link the original callback interposer in separate executables from the clocks."""
    import json
    meta=json.loads((build_dir/"build.json").read_text())
    sdk=Path(meta["sdk"])
    out=build_dir/"observed"
    out.mkdir(exist_ok=True)
    trace=out/"trace.o"
    run(["clang","-O3","-std=c11","-I",SOURCES,"-c",SOURCES/"trace.c","-o",trace])
    families={"production":(build_dir / "historical", Path(meta["historical_runtime"]))}
    families.update({name:(build_dir/"generated"/name,Path(core)/"runtime")for name,core in meta["compilers"].items()})
    for role,(units,runtime) in families.items():
        members=[]
        for root in ROOTS.values():
            path=units/("production.c" if role=="production" and root=="swr_fir_integer" else root+".c")
            unit=out/(role+"-"+root+".c");obj=unit.with_suffix(".o")
            unit.write_text(path.read_text().replace("vive_"+root,"observed_"+root))
            run(["clang","-O3","-march=x86-64","-std=c11","-fPIC","-I",runtime,"-c",unit,"-o",obj])
            members.append(obj)
        for count in (2048,48000):
            run(["clang",build_dir/f"stream-{count}/host.o",build_dir/"resample.o",build_dir/"swresample.o",
                 trace,*members,sdk/"libswresample/libswresample.a",sdk/"libavutil/libavutil.a",
                 "-pthread","-lm","-ldl","-o",out/(role+"-"+str(count))])
