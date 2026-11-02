#!/usr/bin/env python3
"""Build the original Rust76 document-window application and component arms from source."""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
INPUT=HERE/"fifo_source"
RUST_PIN="76e33a06a85d4e5108a59f2aac92070df70e51de"
OWN_EXPORT="ff8eae2e19f0d241b9c1a246dcd48d0551b2f199"
RUST_RENDERER="6910c41526d641c8649905e7339f8f1bd880c87e"
TRIPLE="x86_64-unknown-linux-gnu"
ARMS=("rust","raw","typed","window")


def run(*argv,**kwargs):
    return subprocess.run(argv,check=True,**kwargs)


def output(*argv,**kwargs):
    return subprocess.check_output(argv,text=True,**kwargs)


def git_file(repo,rev,path):
    return output("git","-C",repo,"show",rev+":"+path)


def git_archive(repo,rev,directory,*paths):
    directory.mkdir(parents=True,exist_ok=True)
    with subprocess.Popen(["git","-C",repo,"archive",rev,*paths],stdout=subprocess.PIPE) as archive:
        run("tar","-xf","-","-C",directory,stdin=archive.stdout)
        # BSD tar exits at the end marker before Git finishes writing padding.
        archive.stdout.read()
        if archive.wait():raise RuntimeError("Git source archive failed")


def apply(directory,patch):
    run("git","apply","--no-index","--whitespace=nowarn","-",input=patch,text=True,cwd=directory)


def producer(repo,work,lean,patches=()):
    base=work/"producer"
    core=base/"core"
    lib=work/"lean-lib"
    if not (lib/"Vive/Values/HostOwnedExport.olean").is_file():
        if base.exists():shutil.rmtree(base)
        git_archive(repo,OWN_EXPORT,base,"core/Vive","core/runtime","core/std","core/HostOwnMain.lean")
        for patch in patches:
            run("git","apply","--no-index","--whitespace=nowarn",str(patch),cwd=base,
                env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(base.resolve())))
        env=dict(os.environ,LEAN_PATH=str(lib))
        done=set()
        def compile_module(module):
            if module in done:return
            relative=Path(*module.split("."))
            file=core/relative.with_suffix(".lean")
            for line in file.read_text().splitlines():
                if line.startswith("import "):
                    for child in line.split()[1:]:
                        if child.startswith("Vive."):compile_module(child)
            target=lib/relative.with_suffix(".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            run(lean,"-o",target,file,cwd=core,env=env)
            done.add(module)
        compile_module("Vive.Values.HostOwnedExport")
    return core,dict(os.environ,LEAN_PATH=str(lib),VIVE_STDLIB=str(core/"std"))


def native_source(repo,work,lean,patches=()):
    core,env=producer(repo,work,lean,patches)
    source=work/"native-source"
    source.mkdir(exist_ok=True)
    for header in ("allocation.h","values.h","host_owned_storage.h"):
        shutil.copyfile(core/"runtime"/header,source/header)
    renderer=git_file(repo,RUST_RENDERER,"core/tools/host_owned/render_rust.py")
    (source/"render_typed.py").write_text(renderer)
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        temp=Path(temporary)
        (temp/"render_rust.py").write_text(renderer)
        apply(temp,(INPUT/"raw-bindings.patch").read_text())
        shutil.copyfile(temp/"render_rust.py",source/"render_raw.py")
    for arm in ("typed","window"):
        fixture=work/("fixture-"+arm)
        fixture.mkdir(exist_ok=True)
        library=fixture/"library"
        library.mkdir(exist_ok=True)
        shutil.copyfile(core/"std/owned_deque.vive",library/"owned_deque.vive")
        dependency="library/owned_deque.vive"
        bindings=(INPUT/"owners.api").read_text()
        body=(INPUT/"owners.vive.in").read_text()
        if arm=="window":
            dependency="library/deque_window.vive"
            shutil.copyfile(INPUT/"deque_window.vive",library/"deque_window.vive")
            body+="\n"+(INPUT/"doc-method.vive.inc").read_text()
            bindings+="\n"+(INPUT/"doc-method.api.inc").read_text()
        input_file=fixture/"owners.vive"
        input_file.write_text(body.replace("@CORE_DEQUE@",dependency))
        (fixture/"owners.api").write_text(bindings)
        (fixture/"metadata").write_text(f"DocOwned {input_file} crate::doc::Doc 64 8 vive_rust_drop_doc\n")
        target=source/arm
        target.mkdir(exist_ok=True)
        run(lean,"--run",core/"HostOwnMain.lean",input_file,fixture/"owners.api",fixture/"metadata",target,cwd=core,env=env)
        manifest=json.loads((target/"manifest.json").read_text())
        manifest["rust_thread_profile"]="conditional-send-no-sync"
        manifest["provider_thread_contract"]="same-crate provider: std global alloc/dealloc and drop_in_place<crate::doc::Doc>"
        (target/"rust-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    raw=source/"raw"
    raw.mkdir(exist_ok=True)
    for path in (source/"typed").iterdir():
        if path.name.startswith("DocQueue_") and path.suffix==".c":
            text=path.read_text().partition('__attribute__((visibility("hidden"))) uint32_t vive_typed_')[0]
            # The typed producer added compile-time positive-size assertions
            # and a hidden typed wrapper to each unchanged raw method.
            text="".join(line for line in text.splitlines(True) if '"positive argument object"' not in line)
            (raw/path.name).write_text(text.rstrip("\n")+"\n\n")
        else:shutil.copyfile(path,raw/path.name)
    shutil.copyfile(INPUT/"window.patch",source/"window.patch")
    shutil.copytree(INPUT/"component",source/"component",dirs_exist_ok=True)
    return source


def build_native(source,work,cc,component=False):
    if platform.system()!="Linux" or platform.machine()!="x86_64":raise SystemExit("The original product builds require Linux x86-64.")
    result=work/("component-native" if component else "native")
    for arm in (("window",) if component else ("raw","typed","window")):
        inputs=source/arm
        directory=result/arm
        directory.mkdir(parents=True,exist_ok=True)
        geom=directory/"geometry"
        run(cc,"--target="+TRIPLE,"-std=c11","-O2","-I",source,inputs/"geometry.c","-o",geom)
        geometry=output(geom)
        if arm=="raw":geometry="".join(line for line in geometry.splitlines(True) if not line.startswith("@"))
        (directory/"geometry.txt").write_text(geometry)
        options=[] if arm=="raw" else ["--thread-neutral-provider"]
        run(sys.executable,source/("render_raw.py" if arm=="raw" else "render_typed.py"),*options,
            inputs/"rust-manifest.json",directory/"geometry.txt",directory/"api.rs")
        flags=["-O3","-march=x86-64-v3"] if component else ["-O2"]
        objects=[]
        for unit in [*sorted(inputs.glob("DocQueue_*.c")),inputs/"own_drop.c"]:
            obj=directory/(unit.stem+".o")
            run(cc,"--target="+TRIPLE,"-std=c11",*flags,"-fPIC","-I",source,"-c",unit,"-o",obj)
            objects.append(obj)
        run("ar","rcs",directory/"libvive_doc_queue.a",*objects)
    return result



def cargo_environment(args,target,rustc):
    tools=Path(rustc).resolve().parent if "/" in rustc else None
    env=dict(os.environ,RUSTC=rustc,CARGO_TARGET_DIR=str(target),CARGO_BUILD_JOBS=str(args.jobs),
             RUSTFLAGS="",CC=args.cc,TOKIO_WORKER_THREADS="2",RAYON_NUM_THREADS="2")
    if tools:env["PATH"]=str(tools)+os.pathsep+env["PATH"]
    if args.cargo_home:env["CARGO_HOME"]=str(args.cargo_home.resolve())
    for key in list(env):
        if key.startswith("CARGO_PROFILE_") or key.startswith("VIVE_"):del env[key]
    return env


def source_checkout(work,repo):
    source=work/"rust76"
    if not source.is_dir():
        if repo is None:raise SystemExit("Supply --rust-repo with the pinned upstream commit.")
        run("git","-C",repo.resolve(),"worktree","add","--detach",source,RUST_PIN)
    if output("git","-C",source,"rev-parse","HEAD").strip()!=RUST_PIN:
        raise SystemExit(f"{source} must be the source checkout at {RUST_PIN}.")
    return source


def select_arm(source,native_sources,native,arm):
    patch=(INPUT/"query76.patch").read_text()
    changed=[line.removeprefix("+++ b/") for line in patch.splitlines() if line.startswith("+++ b/")]
    changed.append("crates/query/src/native_doc_queue.rs")
    # Reset only files owned by these substitutions in the task's scratch
    # checkout. This makes an interrupted or reordered arm build repeatable.
    for name in changed:
        file=source/name
        old=subprocess.run(["git","-C",source,"show",RUST_PIN+":"+name],capture_output=True)
        if old.returncode:file.unlink(missing_ok=True)
        else:file.write_bytes(old.stdout)
    if arm=="rust":return
    apply(source,patch)
    shutil.copyfile(native/arm/"api.rs",source/"crates/query/src/native_doc_queue.rs")
    if arm=="window":apply(source,(native_sources/"window.patch").read_text())


def cargo_products(args,work,native_sources,arms):
    source=source_checkout(work,args.rust_repo)
    env=cargo_environment(args,work/"target",args.rustc)
    rustc=output(args.rustc,"-V",env=env).strip()
    cargo=output(args.cargo,"-V",env=env).strip()
    if not rustc.startswith("rustc 1.99.1 ") or not cargo.startswith("cargo 1.99.1 "):
        raise SystemExit("The historical release requires Rust and Cargo 1.99.1.")
    native=work/"native"
    for arm in arms:
        destination=work/"products"/arm
        destination.mkdir(parents=True,exist_ok=True)
        select_arm(source,native_sources,native,arm)
        args_build=[args.cargo,"build","--locked","--offline","--release","--target",TRIPLE,"-p","cli","--bin","defra"]
        arm_env=dict(env)
        if arm!="rust":
            arm_env["VIVE_DOC_QUEUE_NATIVE"]=str(native/arm)
            args_build.extend(["--features","query/vive-owned-doc-queue"])
        started=time.perf_counter_ns()
        run(*args_build,cwd=source,env=arm_env)
        product=destination/"defra"
        shutil.copy2(work/"target"/TRIPLE/"release/defra",product)
        version=json.loads(output(product,"version","--format","json"))
        if version["commit"]!=RUST_PIN:raise ValueError(f"{arm} built with an unexpected database revision")
        result={"arm":arm,"rust_revision":RUST_PIN,"core_basis":OWN_EXPORT,"rustc":rustc,"cargo":cargo,
                "argv":args_build,"elapsed_ns":time.perf_counter_ns()-started,"product":str(product),
                "file_bytes":product.stat().st_size,"version":version}
        (destination/"build.json").write_text(json.dumps(result,indent=2)+"\n")
        print(f"{arm} release {product.stat().st_size:,} bytes",flush=True)


def component_sources(work,inputs):
    component=work/"component"
    code=component/"src"
    code.mkdir(parents=True,exist_ok=True)
    for name in ("Cargo.toml","Cargo.lock"):
        shutil.copyfile(inputs/name,component/name)
    shutil.copyfile(inputs/"main.rs",code/"main.rs")
    return component,code


def fetch_dependencies(args,work):
    source=source_checkout(work,args.rust_repo)
    env=cargo_environment(args,work/"target",args.rustc)
    run(args.cargo,"fetch","--locked","--target",TRIPLE,cwd=source,env=env)
    component,_=component_sources(work,INPUT/"component")
    run(args.cargo,"fetch","--locked","--manifest-path",component/"Cargo.toml",cwd=component,env=env)


def component_product(args,work,native_sources):
    source=source_checkout(work,args.rust_repo)
    native=build_native(native_sources,work,args.cc,component=True)/"window"
    inputs=native_sources/"component"
    component,code=component_sources(work,inputs)
    shutil.copyfile(native/"api.rs",code/"api.rs")
    (code/"doc.rs").write_text(git_file(source,RUST_PIN,"crates/query/src/doc.rs"))
    # This small original provider belongs to the Rust crate that owns Doc.
    # The application source patch is the same provider used by this fixture.
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        tree=Path(tmp)
        originals=re.findall(r"^--- a/(.+)$",(INPUT/"query76.patch").read_text(),re.MULTILINE)
        for name in originals:
            target=tree/name
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_text(git_file(source,RUST_PIN,name))
        apply(tree,(INPUT/"query76.patch").read_text())
        shutil.copyfile(tree/"crates/query/src/native_doc_queue_provider.rs",code/"native_doc_queue_provider.rs")
    obj=component/"control.o"
    run(args.cxx,"-std=c++20","-O3","-march=x86-64-v3","-c",inputs/"control.cpp","-o",obj)
    run("ar","rcs",component/"libwindowcpp.a",obj)
    tools=args.component_toolchain
    rustc=str(tools/"rustc") if tools else "rustc"
    cargo=str(tools/"cargo") if tools else "cargo"
    env=cargo_environment(args,work/"component-target",rustc)
    rust_version=output(rustc,"-V",env=env).strip()
    cargo_version=output(cargo,"-V",env=env).strip()
    if not rust_version.startswith("rustc 1.88.0 ") or not cargo_version.startswith("cargo 1.88.0 "):
        raise SystemExit("The standalone scan requires Rust and Cargo 1.88.0. Supply --component-toolchain with their bin directory.")
    env["RUSTFLAGS"]=f"-C target-cpu=x86-64-v3 -C panic=abort -L native={native} -L native={component} -l static=vive_doc_queue -l static=windowcpp -l dylib=stdc++"
    run(cargo,"build","--locked","--offline","--release","--manifest-path",component/"Cargo.toml",cwd=component,env=env)
    destination=work/"products/cursor-window-component"
    destination.parent.mkdir(exist_ok=True)
    shutil.copy2(work/"component-target/release/cursor-window-component",destination)
    receipt={"rust_revision":RUST_PIN,"core_basis":OWN_EXPORT,"rustc":rust_version,"cargo":cargo_version,
             "clang":output(args.cc,"--version").splitlines()[0],"serde_json":"1.0.149",
             "c_flags":["-O3","-march=x86-64-v3","-fPIC"],"rust_flags":env["RUSTFLAGS"],
             "file_bytes":destination.stat().st_size,"product":str(destination)}
    (destination.parent/"component-build.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(f"four-arm component {destination}",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage",choices=("fetch","emit","native","products","component","all"))
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--vive-repo",type=Path,default=ROOT)
    parser.add_argument("--rust-repo",type=Path,default=os.environ.get("DEFRA_RUST_REPO"))
    parser.add_argument("--native-source",type=Path,help="reuse the historical producer's source-only output")
    parser.add_argument("--arm",action="append",choices=ARMS,help="build just these release arms in the supplied order")
    parser.add_argument("--lean",default=os.environ.get("LEAN","lean"))
    parser.add_argument("--cc",default=os.environ.get("CC","clang-18"))
    parser.add_argument("--cxx",default=os.environ.get("CXX","clang++-18"))
    parser.add_argument("--rustc",default=os.environ.get("RUSTC","rustc"))
    parser.add_argument("--cargo",default=os.environ.get("CARGO","cargo"))
    parser.add_argument("--component-toolchain",type=Path,default=os.environ.get("DEFRA_COMPONENT_TOOLCHAIN"),help="bin directory for the separately pinned Rust/Cargo 1.88.0 scan")
    parser.add_argument("--cargo-home",type=Path,default=os.environ.get("CARGO_HOME"))
    parser.add_argument("--jobs",type=int,default=8)
    args=parser.parse_args()
    work=args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    source=args.native_source.resolve() if args.native_source else work/"native-source"
    if args.stage=="fetch":fetch_dependencies(args,work)
    if args.stage=="emit" or (args.stage=="all" and not args.native_source):source=native_source(args.vive_repo.resolve(),work,args.lean)
    if args.stage in ("native","all"):build_native(source,work,args.cc)
    if args.stage in ("products","all"):cargo_products(args,work,source,args.arm or ARMS)
    if args.stage in ("component","all"):component_product(args,work,source)
if __name__=="__main__":main()
