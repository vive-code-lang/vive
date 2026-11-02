"""Build the original registered slice clients at their public workload revisions."""
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "mutable_groups"))
from prepare import SELECTED, call, emit, stage

SOURCES = json.loads((HERE / "sources.json").read_text())
DISJOINT_ISSUER = "0e200116c19b6912824c182ff68a698926cb65ed"
TRACE_ROLES = {
    "disjoint": ("disjoint-actual-owner-histories", "ranges-on-sibling-owners"),
    "indexed": ("mutable-end-owners", "chunk-rows-shared-settled", "chunk-rows-mutable-owners"),
}


def inputs(cache, role):
    entry = SOURCES[role]
    folder = "slice-disjoint" if entry["family"] == "disjoint" else "slice-chunks"
    paths = ("core/std", "core/bench/" + folder, "core/bench/owned-vector/owner_trace.h",
             "core/bench/typed-slice-loans/lexical/rotation_meter.c")
    return stage(cache, role, entry["source"], paths)


def issuer(cache, family, lake):
    disjoint = family == "disjoint"
    name, revision = ("issuer-disjoint", DISJOINT_ISSUER) if disjoint else ("issuer-selected", SELECTED)
    core = stage(cache, name, revision, ("core",))
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        executable = shutil.which(lake) or lake
        env = os.environ.copy()
        env["PATH"] = str(Path(executable).resolve().parent) + os.pathsep + env["PATH"]
        call([executable, "build", "nativeC"], cwd=core, env=env)
    return core, native


def build(cache, role, cc, rustc, lake):
    family = SOURCES[role]["family"]
    disjoint = family == "disjoint"
    product = cache / "products" / role
    client = product / ("runner" if disjoint else "client")
    if client.is_file():
        return client
    source = inputs(cache, role)
    core, native = issuer(cache, family, lake)
    if disjoint:
        fixture, unit, proc, symbol = source / "bench/slice-disjoint", "pair", "measure_pair", "vive_measure_pair"
    else:
        fixture, unit, proc, symbol = source / "bench/slice-chunks/mutable", "chunks", "chunk_words", "vive_chunk_words"
    product.mkdir(parents=True, exist_ok=True)
    code = product / (unit + ".c")
    emit(native, fixture / "measure.vive", proc, symbol, code, trusted=True)
    flags = ["-O3", "-march=x86-64-v3", "-std=c11", "-I", core / "runtime"]
    obj = product / (unit + ".o")
    call([cc, *flags, "-c", code, "-o", obj])
    marker = source / "bench/typed-slice-loans/lexical/rotation_meter.c"
    call([cc, *flags, "-c", marker, "-o", product / "meter.o"])
    call(["ar", "rcs", product / ("lib" + unit + ".a"), obj, product / "meter.o"])
    call([rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
          fixture / "measure.rs", "-L", product, "-l", "static=" + unit, "-o", client])
    return client


def traces(cache, role, cc, rustc, lake):
    product = cache / "products" / role
    if (product / "release").is_file() and (product / "rust").is_file():
        return product
    family = SOURCES[role]["family"]
    source = inputs(cache, role)
    core, native = issuer(cache, family, lake)
    if family == "disjoint":
        fixture = source / "bench/slice-disjoint"
        entry, proc, symbol = fixture / "owners.vive", "range_case", "vive_range_case"
        driver, stock = fixture / "native.c", fixture / "stock.rs"
    elif role == "chunk-rows-shared-settled":
        fixture = source / "bench/slice-chunks"
        entry, proc, symbol = fixture / "rows/shared.vive", "chunk_history", "vive_chunks"
        driver, stock = fixture / "mutable/native.c", fixture / "rows/shared.rs"
    else:
        fixture = source / "bench/slice-chunks/mutable"
        entry, proc, symbol = fixture / "owners.vive", "owner_chunks", "vive_owner_chunks"
        driver, stock = fixture / "owners.c", fixture / "owners.rs"
    product.mkdir(parents=True, exist_ok=True)
    emit(native, entry, proc, symbol, product / "unit.c")
    call([cc, "-O3", "-std=c11", "-I", product, "-I", core / "runtime", driver, "-o", product / "release"])
    call([rustc, "--edition=2021", "-O", stock, "-o", product / "rust"])
    return product
