"""Issue the actual split traversal, compile its two controls and link both placements."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from model import BASE, FROZEN, HERE, HISTORICAL, TREATMENTS, digest

ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

QUERY = Path("core/bench/slice-split/query")
RESOLVER = "core/bench/slice-match/query-only/Worker.lean"
FIXTURE = "core/bench/slice-chunks/traversal/fixture.c"
CLOCK = "core/bench/owned-vector/driver.c"
BRIDGE = "core/bench/slice-match/query-only/bridge.c"
SAMPLER = "core/bench/btree-into/sample_clear.py"
FLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
RUST = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]


def call(*argv, cwd=None):
    p = subprocess.run(list(map(str, argv)), cwd=cwd, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(f"{' '.join(map(str,argv))}\n{p.stderr or p.stdout}")
    return p.stdout


def inputs(args, role):
    pin, name, private = TREATMENTS.get(role, (BASE, "workload.vive", None))
    root = args.cache / "sources" / (private or pin)
    with issuer_lock(root):
        if not root.is_dir():
            with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
                stage = Path(tmp) / "tree"
                stage.mkdir()
                archive(args.repo, pin, ["core/std", str(QUERY), RESOLVER, FIXTURE, CLOCK, BRIDGE], stage)
                if role == "public-probed":
                    apply_patch(stage, HERE / "source/probed-api.patch")
                elif private:
                    shutil.copyfile(HERE / "source" / name, stage / QUERY / name)
                stage.rename(root)
    return root, root / QUERY / name, private or pin


def common(args):
    target = args.cache / "clock"
    with issuer_lock(target):
        target.mkdir(parents=True, exist_ok=True)
        if not (target / "bridge.o").is_file():
            source, _, _ = inputs(args, "cursor")
            call(args.cc, *FLAGS, "-DPREPARE=prepare_query", "-DKERNEL=run_query", "-c", source / CLOCK, "-o", target / "driver.o")
            call(args.cc, *FLAGS, "-c", source / BRIDGE, "-o", target / "bridge.o")
        if not (target / "sample_clear.py").is_file():
            (target / "sample_clear.py").write_text(call("git", "-C", args.repo, "show", BASE + ":" + SAMPLER))
    return target


def issuer(args, role):
    pin = FROZEN.get(role, HISTORICAL)
    core = args.issuers.get(role if role in FROZEN else "historical") or prepare_core(args.repo, args.cache / "compilers", pin)
    lake = lake_for(core, args.lake)
    binary = core / ".lake/build/bin/nativeC"
    if not binary.is_file():
        with issuer_lock(binary):
            if not binary.is_file():
                call(lake, "build", "nativeC", cwd=core)
    return core, binary, lake, pin


def checked(args, role, kind, pattern, target):
    tree, source, revision = inputs(args, role)
    core, binary, lake, pin = issuer(args, role)
    entry = "split_" + kind
    # Keep the same common C host for both frozen issuers and adapt its typed arguments.
    unit = call(binary, "export", source, entry, "vive_" + entry)
    (target / "unit.c").write_text(unit)
    symbol = call(lake, "env", "lean", "--run", tree / RESOLVER, source, entry, "traverse", cwd=core).strip()
    signature = re.search(r"static inline (?:bool|int) " + symbol + r"\(([^)]+)\)", unit)[1].split(", ")
    formals = ("view","mode","result")
    values = [f"({arg})" if "*" in spec else f"*({arg})" for arg,spec in zip(formals,signature,strict=True)]
    macro = f"-DTRAVERSE(view,mode,result)={symbol}({','.join(values)})"
    common_source, _, _ = inputs(args, "cursor")
    fixture = (common_source / FIXTURE).read_text()
    if pattern == "repeated":
        fixture = fixture.replace("i*UINT64_C(33)+7", "(i & 3)+7")
    (target / "fixture.c").write_text(fixture)
    obj = target / "worker.o"
    call(args.cc, *FLAGS, "-I", core / "runtime", "-I", target, f"-DOWNER={int(kind=='owner')}",
         "-DVIVE_OBSERVE=0", macro, "-c", target / "fixture.c", "-o", obj)
    return obj, args.cc, {"source":revision,"issuer":pin,"traverse":symbol}


def control(args, role, kind, pattern, target):
    if role == "clang":
        obj = target / "worker.o"
        flags = (["-DOWNED"] if kind=="owner" else []) + (["-DREPEATED"] if pattern=="repeated" else [])
        call(args.cxx, "-O3", "-std=c++20", "-stdlib=libstdc++", "-march=x86-64-v3", *flags,
             "-c", HERE/"source/clang-ranges.cpp", "-o", obj)
        return obj,args.cxx,{"source":"6b2b4ab9a246dd0936e7d24fe4e38b13936c4fb2","cxx":call(args.cxx,"--version").splitlines()[0]}
    tree,_,_ = inputs(args,"cursor")
    dynamic = role=="rust-dynamic"
    original = tree / QUERY / "stock.rs" if dynamic else HERE / "source/pure-stock.rs"
    source = original.read_text()
    if pattern=="repeated":
        source=source.replace("i.wrapping_mul(33).wrapping_add(7)","(i & 3) + 7")
    rust = target / "stock.rs"
    rust.write_text(source)
    flags=(["--cfg","owner"] if kind=="owner" else [])+(["--cfg","count_calls"] if role=="rust-counted" else [])
    obj=target/"stock.a"
    call(args.rustc,*RUST,"--crate-name","stock",*flags,rust,"-o",obj)
    return obj,args.cc,{"source":BASE if dynamic else "f5fb27b243e82f99c812d61588d37d2305a6028d",
                       "rust":call(args.rustc,"--version").strip()}


def build(args, clock, key):
    role,kind,pattern=key
    target=args.cache/"products"/role/kind/pattern
    with issuer_lock(target):
        manifest=target/"build.json"
        if manifest.is_file():
            return json.loads(manifest.read_text())
        target.mkdir(parents=True,exist_ok=True)
        if role in TREATMENTS:
            obj,linker,info=checked(args,role,kind,pattern,target)
        else:
            obj,linker,info=control(args,role,kind,pattern,target)
        for layout,objects in (("clock-first",(clock/"driver.o",clock/"bridge.o",obj)),
                               ("kernel-first",(obj,clock/"bridge.o",clock/"driver.o"))):
            exe=target/layout
            call(linker,"-Wl,-u,state_query",*objects,"-pthread","-lm","-ldl","-o",exe)
            for n in (0,1,2,4,5,17,64,4096,65536):
                answer,_=map(int,call(exe,n,2,1).split())
                if answer!=digest(n,pattern):
                    raise ValueError(f"{role}/{kind}/{pattern}/{layout}({n}) returned {answer}")
        record=dict(role=role,kind=kind,pattern=pattern,checked_sizes=[0,1,2,4,5,17,64,4096,65536],**info)
        manifest.write_text(json.dumps(record,indent=2)+"\n")
    return record


def prepare_actors(args, selected):
    pin, _, retained = TREATMENTS["public-probed"]
    args.cache = source_cache(args.cache, "split-equality",
                              [(args.cache / "sources" / (retained or pin), HERE / "source/probed-api.patch")])
    clock=common(args)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        builds=list(pool.map(lambda key:build(args,clock,key),sorted(selected)))
    return clock,builds


def prepare(args, families, cases):
    selected={
        (families[tag][side],families[tag]["kind"],families[tag]["pattern"]) for tag,*_ in cases for side in ("left","right")}
    return prepare_actors(args, selected)
