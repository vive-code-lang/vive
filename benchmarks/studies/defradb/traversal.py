"""Run the original scoped traversal and the pinned k-means assignment on bounded native inputs."""
import csv
import os
from pathlib import Path
import platform
import runpy
import shutil
import tarfile
import urllib.request
from .common import PIN, ROOT, common_root, run, rust_repo, select_core

SLICE = ROOT / "core/bench/defradb-slices"
RUST = os.environ.get("RUSTC", "rustc")
FLAGS = ["--edition=2021", "-Copt-level=3", "-Ccodegen-units=1"]


def emit(out, args):
    core = select_core(args)
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        candidates = list((common_root()/".research-cache/toolchains").glob("lean-4.19.0-*/bin/lean"))
        if not candidates: raise SystemExit("Set LEAN to the Lean 4.19 binary used by this built Core checkout.")
        lean = candidates[0]
    env = dict(os.environ, LEAN_PATH=str(core/".lake/build/lib/lean"))
    (out/"generated.rs").write_text(run(lean,"--run",SLICE/"Emit.lean",env=env,cwd=core))


def words(out,args):
    emit(out,args)
    source=(SLICE/"cost.rs").read_text().replace(
        "let calls = (4_194_304 / n.max(1) as u64).min(131_072);",
        "let calls: u64 = std::env::args().nth(1).unwrap().parse().unwrap();")
    (out/"cost.rs").write_text(source)
    run(os.environ.get("CXX","clang++"),"-std=c++20","-O3","-c",SLICE/"cost.cpp","-o",out/"cpp.o")
    exe=out/"word-update"
    run(RUST,*FLAGS,out/"cost.rs","-Clink-arg="+str(out/"cpp.o"),"-o",exe)
    rows=[]
    for words,trial,method,calls,ns in csv.reader(run(exe,str(args.calls)).splitlines()):
        rows.append({"words":int(words),"balanced_order":int(trial),"arm":method,"calls":int(calls),"elapsed_ns":int(ns)})
    sizes={}
    if platform.system()=="Linux":
        for line in run("nm","-S",exe).splitlines():
            fields=line.split()
            if fields[-1] in {"vive_update","rust_update","cpp_update"}:sizes[fields[-1]]=int(fields[1],16)
    return {"source":"fresh native compiled checked ScopedTraversal and original cost.rs/cost.cpp",
            "observations":rows,"linux_elf_entry_symbol_bytes":sizes,
            "scope":"Six balanced method orders at each original serial-cutoff length. Host-native compiler target. ELF symbol sizes are available on Linux."}


def registry_source(out,name,version):
    package=f"{name}-{version}"
    cached=list((Path.home()/".cargo/registry/src").glob("*/"+package))
    if cached: return cached[0]
    path=out/package
    if not path.is_dir():
        with urllib.request.urlopen(f"https://static.crates.io/crates/{name}/{package}.crate",timeout=30) as source:
            with tarfile.open(fileobj=source,mode="r|gz") as archive:
                archive.extractall(out,filter="data")
    return path


def assignment(out,args):
    repo=rust_repo(args)
    emit(out,args)
    harness=(SLICE/"harness.rs").read_text()
    integ=runpy.run_path(str(SLICE/"integration.py"))
    source=run("git","-C",repo,"show",f"{PIN}:{integ['KMEANS']}")
    # Keep the complete exercised closure. Neither centroid training nor shared
    # squared-distance ranking is called by assign().
    body=source[source.index("const PARALLEL_MIN:"):source.index("fn squared_distance(")]
    centers=source[source.index("pub struct Centroids {"):source.index("    /// The nearest centroid")]+"}\n"
    adapter="""pub(super) fn assignments(sample: &[f32], centers: &Centroids, out: &mut [usize]) {
    assign(sample, centers.dimensions, centers, out);
}\n"""
    cut=body.replace(integ["CUTOFF_ORIGINAL"],integ["CUTOFF_FIRST"])
    generated=integ["replace_helper"](body,"use crate::generated::for_each_parallel;")
    for name,code in [("original",body),("cutoff_first",cut),("substituted",generated)]:
        (out/f"{name}.rs").write_text("use crate::regolith;\n"+centers+code+adapter)
    # Regolith 0.2.1 at the application's pin re-exports the published
    # kovan-queue ArrayQueue. Compile those exact files and its pinned Backoff.
    crossbeam=registry_source(out,"crossbeam-utils","0.8.23")
    kovan=registry_source(out,"kovan-queue","0.1.22")
    dep=out/"libcrossbeam_utils.rlib"
    run(RUST,*FLAGS,"--crate-type=rlib","--crate-name","crossbeam_utils","--cfg",'feature="std"',crossbeam/"src/lib.rs","-o",dep)
    shutil.copyfile(kovan/"src/utils.rs",out/"utils.rs")
    shutil.copyfile(kovan/"src/array_queue.rs",out/"array_queue.rs")
    fixture=harness[harness.index("struct Fixture {"):harness.index("fn validate()")]
    driver=(Path(__file__).with_name("assign_clock.rs")).read_text()
    (out/"main.rs").write_text(fixture+driver)
    exe=out/"kmeans"
    run(RUST,*FLAGS,"-Awarnings","--extern","crossbeam_utils="+str(dep),out/"main.rs","-o",exe)
    calls=min(args.calls,4)
    rows=[]
    for n,dim,k,order,arm,ns in csv.reader(run(exe,str(calls)).splitlines()):
        rows.append({"points":int(n),"dimensions":int(dim),"centroids":int(k),"balanced_order":int(order),
                     "arm":arm,"calls":calls,"elapsed_ns":int(ns)})
    return {"source":"live upstream private assign, original cutoff-first Rust control and checked scoped traversal",
            "rust_revision":PIN,"observations":rows,
            "scope":"Original exact integer-coordinate fixtures, independent squared-distance winner for every point, three arms at all five historical sizes. This measures assignment only. Full k-means training and vector/database operations retain their separate original evidence."}
