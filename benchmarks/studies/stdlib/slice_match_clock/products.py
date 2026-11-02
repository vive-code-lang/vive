"""Reissue the selected Core graph and link each actual slice clock in both orders."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess

from model import HERE, ROOT, answer
from benchmarks.build import build_compiler, lake_for
from benchmarks.source_patches import apply_patch
from benchmarks.studies.stdlib.prepared_queries.products import write_bindings
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

ISSUER = "75888df90246ffdc046e7697d1ec7f1a38b68503"
WHOLE = "ab82a641c77b1a99845ee94e13f65c6f2783ed75"
SCALAR = "d5196080ccd0556ea173379bc9b02d5791e79a10"
EDGE_BASE = "ddfb0e013eb2307e17d38910cade89ed4b93ac37"
GROUP = "3332a460973a09a72886e11b3a7ee736880980a3"
EDGE = "21f8cfe97f259b6542e11a0597fd7ff0fd478b10"
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed", "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
CHECKED = {"whole": {"vive": WHOLE}, "query": {"vive": SCALAR},
           "blocks": {"scalar": SCALAR, "group": GROUP}, "edges": {"scalar": EDGE_BASE, "group": EDGE}}
SLICE = "core/bench/slice-match"
QUERY = SLICE + "/query-only"
PROGRAM = SLICE + "/workload.vive"
CFLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
CXXFLAGS = ["-O3", "-std=c++20", "-march=x86-64-v3"]
RUSTFLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
LAYOUTS = ("clock-first", "kernel-first")


def inputs(args):
    dest = args.cache / "inputs"
    with issuer_lock(dest):
        if not (dest / "ready").exists():
            archive(args.repo, SCALAR, ["core/bench/owned-vector/driver.c", "core/bench/btree-into/sample_clear.py",
                                        *(QUERY + "/" + f for f in ("Worker.lean", "bridge.c", "fixture.c", "stock.rs"))],
                    dest / "regular")
            archive(args.repo, EDGE_BASE, [QUERY + "/" + f for f in ("bridge.c", "fixture.c", "stock.rs")], dest / "edges")
            apply_patch(dest / "edges", HERE / "source/edge-fixture.patch")
            archive(args.repo, WHOLE, [SLICE + "/clock.rs", SLICE + "/stock.rs"], dest / "whole")
            archive(args.repo, FROZEN["after"], [QUERY + "/stock.cpp"], dest / "cpp")
            (dest / "cpp/historical.cpp").write_bytes((dest / "cpp" / QUERY / "stock.cpp").read_bytes())
            for role, rev in FROZEN.items():
                archive(args.repo, rev, [QUERY + "/Worker.lean"], dest / role)
            (dest / "ready").touch()
    return dest


def checked_source(args, revision, bulk):
    tree = args.cache / "sources" / ("word-prefix-control" if bulk else revision)
    with issuer_lock(tree):
        if not (tree / "ready").is_file():
            base = EDGE_BASE if revision in (GROUP, EDGE) else revision
            restore_program(args.repo, base, PROGRAM, tree, unified=revision == FROZEN["after"])
            if revision in (GROUP, EDGE):
                apply_patch(tree, HERE / "source/grouped.patch")
            if bulk:
                apply_patch(tree, HERE / "source/word-prefix.patch")
            (tree / "ready").touch()
    return tree / PROGRAM


def issuer(args, role):
    pin = FROZEN.get(role, ISSUER)
    supplied = args.issuers.get(role if role in FROZEN else "historical")
    core = supplied or prepare_core(args.repo, args.cache, pin)
    binary = core / ".lake/build/bin/nativeC"
    lake = lake_for(core, args.lake)
    if not binary.is_file():
        with issuer_lock(core / ".lake/nativeC"):
            if not binary.is_file():
                build_compiler(core, lake)
    return core, binary, lake, pin


def build(args, panel, role, kind):
    whole, edge = panel == "whole", panel == "edges"
    issuer_role = "after" if role == "bulk" else role
    source = FROZEN["after"] if issuer_role in FROZEN else CHECKED[panel].get(role)
    fixture = "whole" if whole else "edges" if edge else "regular"
    subject = role if issuer_role in FROZEN or role in ("cpp", "rust") else source
    target = args.cache / "products" / fixture / subject / kind
    manifest = target / "build.json"
    with issuer_lock(target):
        if manifest.is_file():
            return json.loads(manifest.read_text())
        target.mkdir(parents=True, exist_ok=True)
        commands = []
        def call(argv, **kwargs):
            commands.append(list(map(str, argv)))
            return subprocess.check_output(argv, **kwargs)

        data = inputs(args)
        host = data / ("edges" if edge else "regular") / QUERY
        entry = "match_" + kind.split("_")[1]
        owner = kind.endswith("_owner")
        symbol = ("vive_" if source else "run_") + entry
        setup = ["-DEDGE_SHAPES"] if edge else []
        obj = target / "kernel.o"
        info = {}
        linker = args.cc
        if source:
            core, binary, lake, pin = issuer(args, issuer_role)
            program = checked_source(args, source, role == "bulk")
            if role == "before" and not (core / "runtime/vive_core.h").is_file():
                wrapper = target / "entry.vive"
                wrapper.write_text("import storage\nimport " + os.path.relpath(program, target) + "\n")
                program = wrapper
            unit = target / "unit.c"
            unit.write_bytes(call([binary, "export", program, entry, symbol], cwd=core))
            compile_flags = [args.cc, *CFLAGS, "-DVIVE_OBSERVE=0", "-I", core / "runtime"]
            if whole:
                call([*compile_flags, "-c", unit, "-o", obj])
            else:
                resolver = data / (issuer_role if issuer_role in FROZEN else "regular") / QUERY / "Worker.lean"
                callee = "word_edge_query" if role == "bulk" else "query"
                query = call([lake, "env", "lean", "--run", resolver, program, entry, callee], cwd=core).decode().strip()
                write_bindings(target, {"QUERY": query})
                call([*compile_flags, *setup, f"-DOWNER={int(owner)}", "-include", target / "bindings.h",
                      "-I", target, "-c", host / "fixture.c", "-o", obj])
                info["query"] = query
            info.update(issuer=pin, source=source)
            if role == "bulk":
                info["control"] = "source/word-prefix.patch"
        elif role == "rust":
            rust = data / "whole" / SLICE / "clock.rs" if whole else host / "stock.rs"
            obj = target / "stock.a"
            cfg = ([] if whole or not owner else ["--cfg", "owner"]) + (["--cfg", "edge_shapes"] if edge else [])
            call([args.rustc, *RUSTFLAGS, *cfg, rust, "-o", obj])
        else:
            linker = args.cxx
            control = (ROOT / "benchmarks/cases/stdlib/slices/std_slice_common/lifecycle.cpp" if whole else
                       HERE / "source/edge.cpp" if edge else data / "cpp/historical.cpp")
            call([linker, *CXXFLAGS, f"-DOWNER={int(owner)}", f"-DENTRY={symbol}", "-I", data / "cpp", "-c", control, "-o", obj])

        clock = data / "regular/core/bench/owned-vector/driver.c"
        driver = target / "driver.o"
        driver_flags = [f"-DKERNEL={symbol}"] if whole else ["-DPREPARE=prepare_query", "-DKERNEL=run_query"]
        call([args.cc, *CFLAGS, *driver_flags, "-c", clock, "-o", driver])
        middle = []
        if not whole:
            middle = [target / "bridge.o"]
            call([args.cc, *CFLAGS, *setup, "-c", host / "bridge.c", "-o", *middle])
        for layout, objects in zip(LAYOUTS, ((driver, *middle, obj), (obj, *middle, driver)), strict=True):
            call([linker, "-Wl,-u," + (symbol if whole else "state_query"), *objects, "-pthread", "-lm", "-ldl", "-o", target / layout])

        checks = []
        for layout in LAYOUTS:
            for n in (0, 1, 7, 8, 9, 17, 4096, 65536):
                for mode in range(12 if edge else 8):
                    result = subprocess.check_output([target / layout, str(n), str(mode), "1"], text=True)
                    witness, elapsed = map(int, result.split())
                    if witness != answer(panel, n, mode) or elapsed <= 0:
                        raise ValueError(f"{panel}/{role}/{kind}/{layout} failed at {n}/{mode}: {result}")
                    checks.append([layout, n, mode, witness])
        info.update(directory=str(target), commands=commands, functional_checks=checks)
        manifest.write_text(json.dumps(info, indent=2) + "\n")
        return info


def prepare(args, panel, roles, kinds):
    tasks = [(role, kind) for role in roles for kind in kinds]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        products = pool.map(lambda item: build(args, panel, *item), tasks)
        return {item: product for item, product in zip(tasks, products, strict=True)}
