#!/usr/bin/env python3
"""Build the actual Rust76 Regolith merge client with one selected vector provider."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
ROOT = STUDY.parents[4]
sys.path.insert(0, str(ROOT / "benchmarks/studies/defradb/service_history"))
from upstream import RUST, application

PUBLIC = ("stock", "borrowed-rust", "c-parent", "c-extent", "c-both", "c-hand", "before", "after", "after-fields", "cpp")
CLIENTS = ("vive_vectors_measure", "vive_vectors_alloc", "vive_vectors_deep", "vive_vectors_tall", "vive_full_alloc")
DEFAULT = ROOT / ".research-cache/benchmarks/core-record-history/callbacks"


def issue(args):
    import importlib.util
    spec = importlib.util.spec_from_file_location("record_issuers", STUDY / "prepare.py")
    compilers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(compilers)
    for role in compilers.CORE:
        core = getattr(args, role + "_core").resolve()
        out = args.units / role
        out.mkdir(parents=True, exist_ok=True)
        for proc, symbol in (("complete_links","vive_vector_link_layout"), ("link_fields","vive_vector_link_fields")):
            compilers.emit(core, STUDY/"source/vector_records.vive", proc, symbol, out/(symbol+".c"))
        shutil.copytree(core/"runtime", out/"runtime", ignore=shutil.ignore_patterns("*.o"), dirs_exist_ok=True)
    compilers.historical_runtime(args.units, args.before_core.resolve())
    (args.units/"issued.json").write_text(json.dumps(compilers.CORE,indent=2)+"\n")


def install(src, role, args):
    crate = src / "crates/storage"
    target = crate / "src/backends/regolith/merge"
    examples = crate / "examples"
    examples.mkdir(exist_ok=True)
    for name in CLIENTS:
        shutil.copyfile(HERE/(name+".rs"), examples/(name+".rs"))
    if role == "stock": return
    subprocess.run(["git","apply",HERE/"vector.patch"], cwd=src, check=True)
    borrowed = role == "borrowed-rust"
    per_field = role in ("c-both","after-fields")
    shutil.copyfile(HERE/("borrowed_layout.rs" if borrowed else "ffi_layout.rs"),target/"vive_link_layout.rs")
    shutil.copyfile(HERE/("ffi_fields.rs" if per_field else "borrowed_fields.rs"),target/"vive_link_fields.rs")
    if borrowed: return
    library = crate / "vive-record-native"
    library.mkdir(exist_ok=True)
    issuer = "after" if role in ("after","after-fields") else "before"
    runtime = args.units/issuer/"runtime"
    if role in ("c-parent","c-extent","c-both","c-hand"):
        runtime = args.units/"historical-runtime"
    generated = args.units/issuer
    if role in ("before","after","after-fields"):
        layouts = [generated/"vive_vector_link_layout.c"]
        if per_field: layouts.append(generated/"vive_vector_link_fields.c")
    elif role == "cpp":
        layouts = [STUDY/"source/hand.cpp"]
    else:
        layouts = [HERE/{"c-parent":"prior_layout.c","c-hand":"hand_layout.c","c-extent":"fitted_layout.c",
                         "c-both":"fitted_layout.c"}[role]]
        if per_field: layouts.append(HERE/"issued_fields.c")
    objects = []
    for i, unit in enumerate(layouts):
        obj = library/f"unit-{i}.o"
        cpp = unit.suffix == ".cpp"
        subprocess.run([args.cxx if cpp else args.cc, "-std=c++20" if cpp else "-std=c11", "-O3","-fPIC",
                        "-I",runtime,*(["-Dcpp_links=vive_vector_link_layout"] if cpp else []),
                        "-c",unit,"-o",obj],check=True)
        objects.append(obj)
    subprocess.run(["ar","rcs",library/"libvive_record.a",*objects],check=True)
    build = crate / "build.rs"
    existing = build.read_text() if build.is_file() else "fn main() {\n}\n"
    link = ('fn main() {\n    println!("cargo:rustc-link-search=native={}/vive-record-native", '
            'env!("CARGO_MANIFEST_DIR"));\n    println!("cargo:rustc-link-lib=static=vive_record");')
    build.write_text(existing.replace("fn main() {",link,1))


def build(args):
    source = application(args.cache, args.rust_repo, args.rust_archive)
    env = {**os.environ, "CARGO_BUILD_JOBS":str(args.jobs), "CC":args.cc, "CXX":args.cxx}
    if args.cargo_home: env["CARGO_HOME"] = str(args.cargo_home.resolve())
    if args.offline: env["CARGO_NET_OFFLINE"] = "true"
    target = (args.target or args.cache/"cargo-target").resolve()
    env["CARGO_TARGET_DIR"] = str(target)
    for role in args.arm or PUBLIC:
        src = args.cache / "applications" / role
        if not src.is_dir():
            shutil.copytree(source,src)
            install(src, role, args)
        binaries = args.cache/"products"/role
        binaries.mkdir(parents=True,exist_ok=True)
        clients = ("vive_vectors_measure",) if args.measure_only else CLIENTS
        # Cargo uses a common target to reuse the pinned upstream dependencies.
        # Remove the storage package products so each copied workspace relinks its actual provider.
        subprocess.run([args.cargo,"clean","--release","-p","storage"],cwd=src,env=env,check=True)
        with (binaries/"build.log").open("w") as log:
            subprocess.run([args.cargo,"build","--release","-p","storage","--no-default-features",
                            *(["--offline"] if args.offline else []),
                            *(a for client in clients for a in ("--example",client))],
                           cwd=src,env=env,stdout=log,stderr=log,check=True)
        for name in clients:
            shutil.copyfile(target/"release/examples"/name,binaries/name)
            (binaries/name).chmod(0o755)
        print(role,len(clients),"registered Rust76 clients",flush=True)
    (args.cache/"products"/"source.json").write_text(json.dumps({
        "upstream":RUST,"core":json.loads((args.units/"issued.json").read_text()) if (args.units/"issued.json").is_file() else {},
        "scope":"Exact historical installed vector modules on the public Rust76 storage crate",
        "tools":{t:subprocess.check_output([exe,"--version"],text=True).splitlines()[0] for t,exe in (
            ("cargo",args.cargo),("cc",args.cc),("cxx",args.cxx))}},indent=2)+"\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("issue","build"))
    p.add_argument("--cache",type=Path,default=DEFAULT)
    p.add_argument("--units",type=Path)
    p.add_argument("--before-core",type=Path)
    p.add_argument("--after-core",type=Path)
    p.add_argument("--arm",choices=PUBLIC,action="append")
    p.add_argument("--rust-repo",type=Path)
    p.add_argument("--rust-archive",type=Path)
    p.add_argument("--cargo-home",type=Path)
    p.add_argument("--target",type=Path)
    p.add_argument("--offline",action="store_true")
    p.add_argument("--measure-only",action="store_true")
    p.add_argument("--cargo",default="cargo")
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--cc",default="clang")
    p.add_argument("--cxx",default="clang++")
    args=p.parse_args()
    args.cache=args.cache.resolve()
    args.cache.mkdir(parents=True,exist_ok=True)
    args.units=(args.units or args.cache/"units").resolve()
    if args.action=="issue": issue(args)
    else: build(args)


if __name__=="__main__":
    main()
