"""Link both frozen compilers and independent native maps to the original marked clients."""

import os
import re
import shutil
import subprocess
from pathlib import Path
from functools import cache

from prepare import HERE, compiler, data, driver, provider, put, run, source_tree
from benchmarks.studies.stdlib.stable_retain.prepare import AFTER, BEFORE


INPUTS = {
    "miss32": ("reused-home", ("fixed65-4096",)),
    "live65": ("reused-home", ("fixed65-4096",)),
    "keys": ("short-tail", ("dense257", "sparse257")),
    "values": ("short-tail", ("dense257", "sparse257")),
    "edit": ("short-tail", ("dense257", "sparse257")),
}


@cache
def widths(family):
    return {(tuple(row[0]), row[1]): row[-1][1] for row in data("originals")[family]["children"]}


def subject(family, kind, shape, layout, role):
    for case, side, program, inp, expected, arm in data("originals")[family]["subjects"]:
        if (case[0], case[1], case[-1], arm) == (kind, shape, layout, role):
            return program, inp, expected, widths(family)[tuple(case), side]
    raise KeyError((family, kind, shape, layout, role))


def checked(args, core, role, operation, spec, revision):
    campaign = "shipping" if args.library == "shipping" else "frozen"
    out = args.cache / campaign / role
    tree = out / "core"
    source = source_tree(args.cache, revision) / "core"
    if not tree.exists():
        tree.parent.mkdir(parents=True, exist_ok=True)
        if args.library == "shipping":
            shutil.copytree(source / "bench", tree / "bench")
            supplied = getattr(args, role + "_stdlib")
            if supplied:
                shutil.copytree(supplied, tree / "std")
            else:
                pin = BEFORE if role == "before" else AFTER
                archive = subprocess.check_output(["git", "-C", args.repo, "archive", pin, "core/std"])
                run(["tar", "-xf", "-", "-C", tree.parent], input=archive)
        elif role == "after":
            shutil.copytree(source, tree)
        else:
            tree.symlink_to(source, target_is_directory=True)
        if role == "after":
            for path in tree.rglob("*.vive"):
                original = path.read_text()
                revised = re.sub(r"^import storage\s*\n", "", original, flags=re.M)
                if revised != original:
                    path.write_text(revised)
    work = out / operation
    target = work / "provider.o"
    if not target.is_file():
        text = data("programs")["text"]
        entry = put(work, "workload.vive", text[spec["entry"]])
        adapter = put(work, "adapter.c", text[spec["adapter"]])
        with (work / "unit.c").open("wb") as unit:
            run([core / ".lake/build/bin/nativeC", "export", entry, spec["procedure"], spec["export"]],
                stdout=unit, env=os.environ | {"VIVE_STDLIB": str(tree / "std")})
        run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-Werror=incompatible-pointer-types",
             "-Werror=implicit-function-declaration", "-I", core / "runtime", "-c", adapter, "-o", target])
    return target


def rust_edits(args, spec):
    out = args.cache / "frozen/rust-edit"
    target = out / "ordinary.a"
    if not target.is_file():
        source = source_tree(args.cache, spec["source"])
        put(out, "word_hash.rs", (source / spec["word_hash"]).read_text())
        entry = put(out, "ordinary.rs", data("programs")["text"][spec["entry"]] + "\n" +
                    (HERE / "edit.rs").read_text())
        run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-O", "-C",
             "target-cpu=x86-64-v3", "--cfg", "keys", entry, "-o", target])
    return target


def build(args, kinds):
    specs = data("programs")
    links, providers = specs["links"], specs["providers"]
    key_program = "short-tail/keys/normal/driver-first"
    source = providers[links[key_program]["provider"]]["source"]
    cases = {}
    for kind in kinds:
        family, shapes = INPUTS[kind]
        operation = kind if kind in ("keys", "values") else "ordinary"
        if operation == "ordinary":
            witness = "early-home/early-home/ordinary/driver-first"
            cpp = links["early-home/original/cpp/driver-first"]["provider"]
            rust = links["occupancy-mask/keys/rust/driver-first"]["provider"]
            rust_object = rust_edits(args, providers[rust])
        else:
            witness = f"short-tail/{kind}/normal/driver-first"
            cpp = links[f"occupancy-mask-cxx/{kind}/cpp/driver-first"]["provider"]
            rust = links[f"occupancy-mask/{kind}/rust/driver-first"]["provider"]
            rust_object = provider(args, rust)
        spec = providers[links[witness]["provider"]]
        objects = {"cpp": provider(args, cpp), "rust": rust_object}
        for role, pin in (("before", BEFORE), ("after", AFTER)):
            supplied = getattr(args, role + "_core")
            core = supplied.resolve() if supplied else compiler(args, pin).parents[3]
            objects[role] = checked(args, core, role, operation, spec, source)
        for shape in shapes:
            for layout in ("driver-first", "adapter-first"):
                baseline = "original" if family == "reused-home" else "normal"
                program, inp, expected, baseline_width = subject(family, kind, shape, layout, baseline)
                clock = driver(args, links[program]["driver"])
                calls = next(int(row["calls_per_child"]) for row in data("originals")[family]["table"]
                             if (row["kind"], row["shape"], row["layout"]) == (kind, shape, layout))
                arms = {}
                for role, obj in objects.items():
                    gold, width = expected, baseline_width
                    if operation != "ordinary" and role in ("cpp", "rust"):
                        native_family = "occupancy-mask-cxx" if role == "cpp" else "occupancy-mask"
                        _, _, gold, width = subject(native_family, kind, shape, layout, role)
                    campaign = "shipping" if args.library == "shipping" else "frozen"
                    target = args.cache / campaign / "linked" / kind / layout / role
                    target.parent.mkdir(parents=True, exist_ok=True)
                    if not target.is_file():
                        order = (clock, obj) if layout == "driver-first" else (obj, clock)
                        run([args.cxx, "-stdlib=libstdc++", "-Wl,-u,prepare", *order,
                             "-ldl", "-lpthread", "-lm", "-o", target])
                    arms[role] = {"exe": str(target), "input": inp, "expected": gold, "bytes": width}
                cases["/".join((kind, shape, layout))] = {"calls": calls, "arms": arms}
    return cases
