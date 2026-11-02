"""Build the original mutable resident-visit actors from public Git trees."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "mutable_groups"))
from prepare import call, stage
sys.path.pop(0)

SOURCES = json.loads((HERE / "sources.json").read_text())
INPUTS = ("core/std", "core/bench/slice-edit", "core/bench/typed-slice-loans/lexical/rotation_meter.c")


def compiler(cache, revision, lake):
    core = stage(cache, "issuer-" + revision[:9], revision, ("core",))
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        # This Lake generation can start Reference.Operations before its output directory exists.
        (core / ".lake/build/lib/lean/Vive/Values/Reference").mkdir(parents=True, exist_ok=True)
        executable = Path(shutil.which(lake) or lake).resolve()
        env = os.environ.copy()
        env["PATH"] = str(executable.parent) + os.pathsep + env["PATH"]
        call([executable, "build", "nativeC"], cwd=core, env=env)
    return core, native


def build(cache, role, cc, rustc, lake):
    product = cache / "products" / role
    client = product / "client"
    if client.is_file():
        return client
    spec = SOURCES[role]
    source = stage(cache, "workload-" + spec["public"][:9], spec["public"], INPUTS)
    core, native = compiler(cache, spec["issuer"], lake)
    fixture = source / "bench/slice-edit"
    measure = fixture / "measure.vive"
    product.mkdir(parents=True, exist_ok=True)
    root = measure
    flags = ["-O3", "-std=c11", "-I", core / "runtime"]
    if "private_handler" in spec:
        root = product / "private-callback.vive"
        root.write_text("import " + os.path.relpath(measure, product) + "\nimport sibling.vive\n")
        name = spec["private_handler"]
        (product / "sibling.vive").write_text(
            f"import storage\nprivate proc {name} in value:word ok = err =\n"
            "  add value value 7\n  return ok\nend\n")
    else:
        flags.insert(1, "-march=x86-64-v3")
    objects = []
    for kind in ("words", "boxes"):
        entry = root if kind == "words" else measure
        symbol = "edit_" + kind
        code, obj = product / (kind + ".c"), product / (kind + ".o")
        env = {**os.environ, "VIVE_STDLIB": str(source / "std")}
        with code.open("wb") as out:
            call([native, "export", entry, symbol, "vive_" + symbol, "--trust-foreign-module", measure],
                 stdout=out, env=env)
        if role == "direct-prototype":
            call(["patch", "--quiet", code, HERE / "prototype" / (kind + ".patch")])
        call([cc, *flags, "-c", code, "-o", obj])
        objects.append(obj)
    marker = product / "marker.o"
    call([cc, "-O3", "-c", source / "bench/typed-slice-loans/lexical/rotation_meter.c", "-o", marker])
    call(["ar", "rcs", product / "libedit.a", *objects, marker])
    call([rustc, "--edition=2024", "-O", "-Ctarget-cpu=x86-64-v3", "-Clinker=" + cc,
          fixture / "measure.rs", "-L", "native=" + str(product), "-l", "static=edit", "-o", client])
    return client
