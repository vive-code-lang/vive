#!/usr/bin/env python3
"""Build the original record controls and selected Core issuers for one host."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
ROOT = HERE.parents[4]
CACHE = ROOT / ".research-cache/benchmarks/core-record-history"
PARENTS = ("before_join", "after_join", "two_loops", "branch_join")
FIELDS = ("last_field", "root_partial", "last_record")
HISTORICAL_JOIN = ("prior", "selected", "separate", "rust", "cpp")
JOIN_ROLES = (*HISTORICAL_JOIN, "before", "after")
CORE = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
        "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}


def run(argv, *, cwd=None, stdout=None):
    subprocess.run(argv, cwd=cwd, stdout=stdout, check=True)


def emit(core, source, procedure, symbol, output):
    directory = output.parent
    directory.mkdir(parents=True, exist_ok=True)
    text = source.read_text().removeprefix("import storage\n")
    legacy = "import storage" in (core / "std/bit_reader_le.vive").read_text().splitlines()
    unit = directory / (procedure + ".vive")
    unit.write_text(("import storage\n" if legacy else "") + text)
    with output.open("wb") as stream:
        run([core / ".lake/build/bin/nativeC", "export", unit, procedure, symbol],
            cwd=core, stdout=stream)


def historical_runtime(cache, before_core):
    directory = cache / "historical-runtime"
    directory.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(before_core/"runtime/values.h", directory/"values.h")
    shutil.copyfile(before_core/"runtime/allocation.h", directory/"allocation.h")
    run(["patch", "-s", "-p1", "-i", HERE/"source/historical-runtime.patch"], cwd=directory)
    return directory


def historical_join(role, name, out):
    original = HERE / "issued/parents" / ("base" if role == "prior" else "selected")
    src = (original / ("vive_" + name + ".c")).read_text()
    if role == "separate":
        src = src.replace("static inline bool vv_p_0(", "static __attribute__((noinline)) bool vv_p_0(")
    if role in ("cpp", "rust"):
        public = src[src.index("bool vive_" + name + "("):]
        header = next(line.removesuffix(";") for line in src.splitlines()
                      if line.startswith("static inline bool vv_p_0("))
        hand = ("extern bool hand_" + name + "(const uint8_t*,size_t,const uint8_t*,size_t,"
                "const uint8_t*,size_t,uint64_t,uint64_t,uint64_t,uint64_t,"
                "uint64_t*,uint64_t*,uint64_t*,uint64_t*,uint64_t*);")
        call = ("return hand_" + name + "(a0->data,a0->len,a1->data,a1->len,a2->data,a2->len,"
                "*a3,*a4,*a5,*a6,a7,a8,a9,a10,a11);")
        src = '#include "values.h"\n#include <pthread.h>\n' + hand + "\n" + header + " { " + call + " }\n" + public
    out.write_text(src)


def library(cc, files, runtime, output, *, extras=(), hook=True):
    directory = output.parent
    objects = []
    for i, file in enumerate(files):
        obj = directory / f"unit-{i}.o"
        flags = ["-Dpthread_create=record_pthread_create"] if hook else []
        run([cc, "-std=c11", "-O3", "-fPIC", "-pthread", "-I", runtime, *flags,
             "-c", file, "-o", obj])
        objects.append(obj)
    link = "-dynamiclib" if platform.system() == "Darwin" else "-shared"
    hook_file = [HERE / "joined/thread_hook.c"] if hook else []
    run([cc, "-O3", "-fPIC", link, "-pthread", *objects, *hook_file, *extras, "-o", output])


def clock_flags():
    return ["-D_DARWIN_C_SOURCE"] if platform.system() == "Darwin" else []


def build_join(args):
    directory = args.cache / "joined"
    directory.mkdir(parents=True, exist_ok=True)
    run([args.cc, "-std=c11", "-O3", *clock_flags(), HERE / "joined/time.c",
         *([] if platform.system() == "Darwin" else ["-ldl"]), "-o", directory / "clock"])

    original_header = historical_runtime(args.cache, args.before_core)
    def build(role):
        core = getattr(args, role + "_core") if role in CORE else args.before_core
        out = directory / role
        out.mkdir(exist_ok=True)
        sources = []
        for name in PARENTS:
            src = out / ("vive_" + name + ".c")
            if role in CORE:
                emit(core, HERE / "source/joined_parents.vive", name, "vive_" + name, src)
            else:
                historical_join(role, name, src)
            sources.append(src)
        objects = []
        if role in ("rust", "cpp"):
            sources.append(HERE / "joined/join.c")
            if role == "rust":
                obj = out / "hand.a"
                run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                     "-Cpanic=abort", "-Crelocation-model=pic", HERE / "joined/parent.rs", "-o", obj])
            else:
                obj = out / "hand.o"
                run([args.cxx, "-std=c++20", "-O3", "-fPIC", "-c", HERE / "joined/parent.cpp", "-o", obj])
            objects.append(obj)
        if role in CORE:
            sources.append(core / "runtime/runtime.c")
        library(args.cc, sources, core/"runtime" if role in CORE else original_header, out/"records.so", extras=objects)
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(build, JOIN_ROLES))


def build_leaf(args):
    directory = args.cache / "leaf"
    directory.mkdir(parents=True, exist_ok=True)
    original_header = historical_runtime(args.cache, args.before_core)
    roles = json.loads((HERE / "issued/leaf/roles.json").read_text())
    cohorts = {"initial": ("parent", "candidate"), "small": ("candidate", "small"),
               "row": ("candidate", "room", "row-control"), "fitted": ("parent", "candidate", "fitted"),
               "frozen": ("before", "after"), "tails": ("after","short-tail","fitted-complete"),
               "remainders": ("after","residual","unsigned-extent")}
    for target in ("generic", "native"):
        out = directory / target
        out.mkdir(exist_ok=True)
        native = ["-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"] if target == "native" else []
        cpp = out / "cpp.o"
        rust = out / "rust.o"
        run([args.cxx, "-std=c++20", "-O3", *native, "-c", HERE / "source/hand.cpp", "-o", cpp])
        run([args.rustc, "--edition=2021", "--crate-type=lib", "--emit=obj", "-Copt-level=3",
             "-Cpanic=abort", *(["-Ctarget-cpu=native"] if native else []), HERE / "source/hand.rs", "-o", rust])
        for cohort, issuers in cohorts.items():
            objects = []
            aliases = ("base", "opt") if len(issuers) == 2 else ("base", "room", "opt")
            for issuer, alias in zip(issuers, aliases):
                control = issuer in ("short-tail","fitted-complete","residual","unsigned-extent")
                core = args.after_core if control else getattr(args, issuer + "_core") if issuer in CORE else args.before_core
                for name in ("links", *FIELDS):
                    obj = out / f"{cohort}-{alias}-{name}.o"
                    if issuer in CORE or control:
                        source = HERE / "source/vector_records.vive" if name == "links" else (
                            HERE / "source/root_partial.vive" if name == "root_partial" else
                            ROOT / "core/bench/optimizer/byte-equality/cases.vive")
                        src = out / f"{issuer}-{name}.c"
                        emit(core, source, "complete_links" if name == "links" else name, "vive_" + name, src)
                        if control:
                            from controls import field_tail
                            src.write_text(field_tail(src.read_text(),name,issuer))
                    else:
                        src = HERE / "issued/leaf" / roles[issuer][name]
                    header = core/"runtime" if issuer in CORE or control else original_header
                    run([args.cc, "-std=c11", "-O3", *native, "-I", header,
                         f"-Dvive_{name}={alias}_{name}", "-c", src, "-o", obj])
                    objects.append(obj)
            timer = HERE / "source" / ("leaf_clock.c" if len(issuers) == 3 else "leaf_clock_four.c")
            run([args.cc, "-O3", *clock_flags(), *native, timer, *objects, cpp, rust, "-o", out / cohort])
            if cohort in ("tails","remainders"):
                run([args.cxx, "-std=c++20", "-O3", *native, "-I", HERE, "-I", ROOT/"benchmarks/native",
                     HERE/"source/tail_grade.cpp", *objects, cpp, rust, "-o", out/(cohort+"-grade")])


def build_rust(args):
    directory = args.cache / "rust"
    roles = json.loads((HERE / "issued/rust/roles.json").read_text())
    for profile, modules in roles.items():
        out = directory / profile
        out.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / "source/rust_clock.rs", out / "main.rs")
        for dest, source in modules.items():
            shutil.copyfile(HERE / "issued/rust" / source, out / dest)
        for target in ("generic", "native"):
            flags = ["-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"] if target == "native" else []
            obj = out / (target + ".o")
            run([args.cxx, "-std=c++20", "-O3", *flags, "-c", HERE / "source/rust_clock_control.cpp", "-o", obj])
            run([args.rustc, "--edition=2021", "-Copt-level=3", *(["-Ctarget-cpu=native"] if flags else []),
                 out / "main.rs", "-C", "link-arg=" + str(obj), "-o", out / target])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("families", nargs="+", choices=("joined", "leaf", "rust", "frames"))
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--before-core", type=Path)
    p.add_argument("--after-core", type=Path)
    p.add_argument("--cc", default="clang")
    p.add_argument("--cxx", default="clang++")
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    needs_core = any(family != "rust" for family in args.families)
    if needs_core and not (args.before_core and args.after_core):
        p.error("joined, leaf and frames need --before-core and --after-core")
    for role in CORE:
        path = getattr(args, role+"_core")
        if path is not None: setattr(args,role+"_core",path.resolve())
    for name in args.families:
        if name == "frames":
            from frames import prepare
            prepare(args)
        else:
            {"joined": build_join, "leaf": build_leaf, "rust": build_rust}[name](args)
    args.cache.mkdir(parents=True, exist_ok=True)
    if needs_core:
        (args.cache / "issuer-paths.json").write_text(json.dumps({k:str(getattr(args,k+"_core")) for k in CORE})+"\n")
    (args.cache / "toolchain.json").write_text(json.dumps({
        "compiler_sources": CORE, "tools": {tool: subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
        for tool, exe in (("cc", args.cc), ("cxx", args.cxx), ("rustc", args.rustc))},
        "platform": platform.platform()}, indent=2) + "\n")
    print(args.cache)


if __name__ == "__main__":
    main()
