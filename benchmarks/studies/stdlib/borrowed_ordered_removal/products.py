"""Build the marked ordered-removal programs from their checked source."""
from pathlib import Path
import json
import os
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import command
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core


HISTORY = json.loads((HERE / "source/history.json").read_text())
BASE = HISTORY["public_base"]
ISSUERS = {"historical": BASE, **HISTORY["frozen_issuers"]}
CLIENT = Path("core/bench/btree-order")
DRIVER = "core/bench/btree-retain/cost.c"
GRAPH = [str(CLIENT / "bulk_drain.vive"), "core/std/btree_set.vive", "core/std/btree.vive",
         "core/std/key_value.vive", "core/std/word_ranges.vive"]
MARKS = """#include <valgrind/callgrind.h>
static uint64_t elapsed_ns;
void tree_start(void) { CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; }
void tree_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; ++elapsed_ns; }
"""


def issuer(args, role):
    if role in args.issuers:
        return args.issuers[role]
    core = prepare_core(args.repo, args.cache / "compilers", ISSUERS[role])
    with issuer_lock(core / ".lake/build/bin/nativeC"):
        lake = shutil.which(args.lake) or args.lake
        env = os.environ | {"PATH": str(Path(lake).resolve().parent) + os.pathsep + os.environ["PATH"]}
        command([lake, "build", "nativeC"], cwd=core, env=env)
    return core


def source_for(repo, root, role):
    archive(repo, BASE, GRAPH, root)
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(root.parent)}
    command(["git", "apply", HERE / "source/release.patch"], cwd=root, env=env)
    if role == "read-first":
        command(["git", "apply", HERE / "source/read-first.patch"], cwd=root, env=env)
    if role == "after":
        # The unified frontend includes storage directly. Keep every executable operation.
        for path in root.rglob("*.vive"):
            path.write_text(path.read_text().removeprefix("import storage\n"))
    source = root / CLIENT / "remove_cost.vive"
    shutil.copyfile(HERE / "source/remove_cost.vive", source)
    return source


def build(args):
    products = args.cache / "products"
    with issuer_lock(products):
        if (products / "build.json").is_file():
            return products
        cores = {role: issuer(args, role) for role in ISSUERS}
        with tempfile.TemporaryDirectory(dir=products.parent) as temporary:
            stage = Path(temporary) / "products"
            stage.mkdir()
            commands = []
            flags = ["-O3", "-march=x86-64-v3"]
            archive(args.repo, BASE, [DRIVER], stage)
            driver = (stage / DRIVER).read_text()
            begin = driver.index("static uint64_t start_ns")
            end = driver.index("extern bool vive_measure_map", begin)
            (stage / "marked.c").write_text(driver[:begin] + MARKS + driver[end:])
            command([args.cc, *flags, "-std=c11", "-Dvive_measure_map=vive_measure_entry",
                     "-Dvive_measure_set=vive_measure_value", "-c", stage / "marked.c", "-o",
                     stage / "driver.o"], log=commands)
            objects = {}
            for role in ("release", "read-first", "before", "after"):
                core = cores[role if role in ("before", "after") else "historical"]
                folder = stage / role
                source = source_for(args.repo, folder, role)
                objects[role] = []
                for api in ("entry", "value"):
                    generated = command([core / ".lake/build/bin/nativeC", "export", source,
                                         "remove_word_" + api, "vive_measure_" + api,
                                         "--trust-foreign-module", source], log=commands)
                    unit, obj = folder / (api + ".c"), folder / (api + ".o")
                    unit.write_text(generated)
                    command([args.cc, *flags, "-std=c11", "-I", core / "runtime", "-c", unit, "-o", obj],
                            log=commands)
                    objects[role].append(obj)
                command([args.cc, *flags, "-c", HERE / "source/hooks.c", "-o", folder / "hooks.o"],
                        log=commands)
                objects[role].append(folder / "hooks.o")
            command([args.cxx, *flags, "-std=c++20", "-c", HERE / "source/remove_cost.cpp",
                     "-o", stage / "cpp.o"], log=commands)
            command([args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
                     "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3", HERE / "source/remove_cost.rs",
                     "-o", stage / "rust.a"], log=commands)
            objects.update(cpp=[stage / "cpp.o"], rust=[stage / "rust.a"])
            for role, operands in objects.items():
                command([args.cxx, "-march=x86-64-v3", stage / "driver.o", *operands, "-lpthread",
                         "-ldl", "-lm", "-o", stage / (role + "-probe")], log=commands)
            manifest = {"source_base": BASE, "issuers": ISSUERS,
                        "versions": {name: command([tool, "--version"]).splitlines()[0] for name, tool in
                                     (("cc", args.cc), ("cxx", args.cxx), ("rustc", args.rustc))},
                        "commands": [[arg.replace(str(stage), "$PRODUCTS") for arg in argv]
                                     for argv in commands]}
            (stage / "build.json").write_text(json.dumps(manifest, indent=2) + "\n")
            stage.rename(products)
    return products
