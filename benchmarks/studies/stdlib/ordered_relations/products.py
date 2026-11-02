"""Rebuild the checked BTreeSet relation treatments and the original C ABI controls."""
from functools import cache
from pathlib import Path
import json
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from resident import instrument
from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.studies.defradb.fifo_build import git_archive
from benchmarks.studies.stdlib.hash_policies.products import CORE_INPUTS, build_lock, compiler, version

SOURCE = "2b88ac181fe94e8aa5c57c982d75a99115137b30"
ORIGINAL_CORE = "7ec3652338550ef92202efaf5b5e36bbf9559fdb"
COMPILERS = {"original": ORIGINAL_CORE, "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
             "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
TREATMENTS = ("baseline", "endpoints", "split")
PROGRAM = Path("core/bench/btree-relations")
DRIVER = Path("core/bench/owned-vector/driver.c")
FILES = (str(PROGRAM/"set_relations.vive"), str(PROGRAM/"controls.rs"), str(PROGRAM/"controls.cpp"),
         str(DRIVER), "core/std/btree_set.vive", "core/std/btree.vive", "core/std/word_ranges.vive", "core/std/key_value.vive")
X86 = platform.machine().lower() in ("amd64", "x86_64")
CFLAGS = ["-O3", *(["-march=x86-64-v3"] if X86 else [])]
RUSTFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
             *(["-Ctarget-cpu=x86-64-v3"] if X86 else [])]
ARMS = {"variants": TREATMENTS, "first": ("baseline", "endpoints", "rust", "gxx"),
        "selected": ("split", "rust", "gxx"),
        "resident": ("before-current", "after-current", "rust", "cpp"),
        "shipping": ("split", "probe", "before-current", "after-current", "after-direct", "rust", "cpp"),
        "frozen": tuple(f"{edition}-{treatment}" for edition in ("before", "after") for treatment in TREATMENTS) + ("rust", "cpp")}


def stage_programs(args):
    folder = args.cache/"sources"/SOURCE
    folder.mkdir(parents=True, exist_ok=True)
    selected = folder/"split"
    if not selected.is_dir():
        with tempfile.TemporaryDirectory(dir=folder) as scratch:
            target = Path(scratch)/"inputs"
            git_archive(args.repo, SOURCE, target, *FILES)
            target.rename(selected)
    if args.kind in ("shipping", "resident") and not (folder/"current").is_dir():
        with tempfile.TemporaryDirectory(dir=folder) as scratch:
            target = Path(scratch)/"inputs"
            shutil.copytree(selected,target)
            git_archive(args.repo,COMPILERS["before"],target,*(p for p in FILES if p.startswith("core/std/")))
            target.rename(folder/"current")
    if args.kind=="resident" and not (folder/"resident").is_dir():
        with tempfile.TemporaryDirectory(dir=folder) as scratch:
            target = Path(scratch)/"inputs"
            shutil.copytree(folder/"current",target)
            instrument(target, PROGRAM, DRIVER)
            target.rename(folder/"resident")
    roles = [("baseline","split","baseline"),("endpoints","split","endpoints")]
    if args.kind=="shipping":
        roles.extend((("probe","split","direct-probe"),("direct","current","direct-probe")))
    for role,base,patch in roles:
        if (folder/role).is_dir():
            continue
        with tempfile.TemporaryDirectory(dir=folder) as scratch:
            target = Path(scratch)/"inputs"
            shutil.copytree(folder/base,target)
            apply_patch(target, HERE / (patch + ".patch"), "--whitespace=nowarn")
            target.rename(folder/role)
    return folder

def core_for(args, edition, build):
    if edition != "original":
        return compiler(args, edition, build=build)
    if args.original_core:
        return args.original_core.resolve()
    root = args.cache/"issuers"/ORIGINAL_CORE
    if not root.is_dir():
        root.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.parent) as scratch:
            target = Path(scratch)/"issuer"
            git_archive(args.repo, ORIGINAL_CORE, target, *("core/"+name for name in CORE_INPUTS))
            target.rename(root)
    core = root/"core"
    if build and not (core/".lake/build/bin/nativeC").is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def checked_sources(folder, inputs):
    if not folder.is_dir():
        folder.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=folder.parent) as scratch:
            target = Path(scratch)/"checked"
            for source in inputs.rglob("*.vive"):
                output = target/source.relative_to(inputs)
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(re.sub(rb"(?m)^import storage[ \t]*\r?\n", b"", source.read_bytes()))
            target.rename(folder)
    return folder


@cache
def tool_version(tool):
    return version(tool)


def compile_program(args, folder, inputs, arm, cores):
    target = folder/arm
    target.mkdir(parents=True, exist_ok=True)
    product, stamp = target/"set_relations", target/"build.json"
    control = arm in ("rust", "cpp", "gxx")
    if control:
        edition, treatment = None, "split"
    elif "-" in arm:
        edition, treatment = arm.split("-", 1)
    else:
        edition, treatment = "original", arm
    cc = args.gcc if edition=="original" or arm=="gxx" or (arm=="rust" and args.kind not in ("frozen","shipping","resident")) else args.cc
    library = COMPILERS["before"] if treatment in ("current","direct") else SOURCE
    metadata = {"arm":arm, "source":SOURCE, "library":library, "issuer":COMPILERS.get(edition), "cc":tool_version(cc), "flags":CFLAGS}
    if arm=="rust": metadata["rustc"] = tool_version(args.rustc)
    if arm in ("cpp","gxx"): metadata["cxx"] = tool_version(args.cxx if arm=="cpp" else args.gxx)
    if product.is_file() and stamp.is_file() and json.loads(stamp.read_text())==metadata:
        return product
    source_role = "resident" if args.kind=="resident" else treatment
    base = inputs/source_role
    compiled = target/"kernel.o"
    linker = cc
    symbol = "run_set_relations" if control else "vive_set_relations"
    clock = target/"clock.o"
    subprocess.run([cc,*CFLAGS,"-std=c11","-DKERNEL="+symbol,"-c",base/DRIVER,"-o",clock],check=True)
    objects = [clock]
    if args.kind=="resident":
        meter = target/"meter.o"
        defines = ["-DMARK_QUERY_INSTRUCTIONS"] if args.instructions else []
        subprocess.run([cc,*CFLAGS,*defines,"-std=c11","-c",HERE/"resident_meter.c","-o",meter],check=True)
        objects.append(meter)
    if arm=="rust":
        library = target/"rust.a"
        subprocess.run([args.rustc,*RUSTFLAGS,base/PROGRAM/"controls.rs","-o",library],check=True)
        objects.append(library)
    elif arm in ("cpp","gxx"):
        linker = args.cxx if arm=="cpp" else args.gxx
        subprocess.run([linker,*CFLAGS,"-std=c++20","-c",base/PROGRAM/"controls.cpp","-o",compiled],check=True)
        objects.append(compiled)
    else:
        core = cores[edition]
        runtime = core/"runtime"
        source = checked_sources(args.cache/"checked"/SOURCE/source_role,base) if edition=="after" else base
        generated = target/"set_relations.c"
        unit = source/PROGRAM/"set_relations.vive"
        grants = ["--trust-foreign-module",unit] if args.kind=="resident" else []
        with generated.open("wb") as output:
            subprocess.run([core/".lake/build/bin/nativeC","export",unit,"set_relations_run",symbol,*grants],
                           stdout=output,check=True)
        subprocess.run([cc,*CFLAGS,"-std=c11","-I",runtime,"-c",generated,"-o",compiled],check=True)
        objects.append(compiled)
        if edition!="original":
            support = target/"runtime.o"
            subprocess.run([cc,*CFLAGS,"-std=c11","-I",runtime,"-c",runtime/"runtime.c","-o",support],check=True)
            objects.append(support)
    subprocess.run([linker,*objects,"-pthread","-lm","-ldl","-o",product],check=True)
    stamp.write_text(json.dumps(metadata,indent=2)+"\n")
    return product


def prepare(args):
    if args.kind == "shipping":
        args.cache = source_cache(args.cache, "ordered-relations",
                                  [(args.cache / "sources" / SOURCE / role, HERE / "direct-probe.patch")
                                   for role in ("probe", "direct")])
    with build_lock(args.cache):
        inputs = stage_programs(args)
        editions = {"frozen":("before","after"), "resident":("before","after"), "shipping":("original","before","after")}.get(args.kind,("original",))
        cores = {edition:core_for(args,edition,not args.stage_only) for edition in editions}
        if args.stage_only:
            return inputs, {}
        products = {}
        for arm in ARMS[args.kind]:
            modern = arm.startswith(("before-","after-")) or arm=="cpp" or (arm=="rust" and args.kind in ("frozen","shipping","resident"))
            family = "frozen" if modern else "historical"
            if args.kind=="resident":
                family = "resident-marked" if args.instructions else "resident-clock"
            products[arm] = compile_program(args,args.cache/"products"/family,inputs,arm,cores)
    return inputs, products
