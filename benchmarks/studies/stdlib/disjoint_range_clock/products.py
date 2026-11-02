"""Issue and link the R010 disjoint-range C/Rust programs in both original layouts."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
INPUT = json.loads((HERE / "inputs.json").read_text())
sys.path.insert(0, str(HERE.parent / "mutable_groups"))
from prepare import call, stage
sys.path.pop(0)


def prepare(cache, cc, rustc, lake):
    source = stage(cache, "range-source", INPUT["source"], ("core/std", "core/bench/slice-disjoint"))
    core = stage(cache, "range-issuer", INPUT["issuer"], ("core",))
    native = core / ".lake/build/bin/nativeC"
    if not native.is_file():
        # This Lake generation can start Reference.Operations before its output directory exists.
        (core / ".lake/build/lib/lean/Vive/Values/Reference").mkdir(parents=True, exist_ok=True)
        executable = Path(shutil.which(lake) or lake).resolve()
        call([executable, "build", "nativeC"], cwd=core,
             env={**os.environ, "PATH": str(executable.parent) + os.pathsep + os.environ["PATH"]})
    work = source / "bench/slice-disjoint/range-clock.vive"
    shutil.copyfile(HERE / "workload.vive", work)
    products = cache / "products"
    products.mkdir(parents=True, exist_ok=True)
    with (products / "unit.c").open("wb") as out:
        call([native, "export", work, "measure_ranges", "vive_ranges", "--trust-foreign-module", work],
             stdout=out, env={**os.environ, "VIVE_STDLIB": str(source / "std")})
    flags = [cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", core / "runtime"]
    for obj, file, definitions in (("vive", products / "unit.c", []), ("clock", HERE / "clock.c", []),
                                    ("control", HERE / "clock.c", ["-DRANGE_CONTROL"]),
                                    ("vive-driver", HERE / "driver.c", ["-DVIVE_RANGE"]),
                                    ("rust-driver", HERE / "driver.c", [])):
        call([*flags, *definitions, "-c", file, "-o", products / (obj + ".o")])
    call([rustc, "--edition=2021", "--crate-type=staticlib", "-C", "opt-level=3",
          "-C", "target-cpu=x86-64-v3", HERE / "stock.rs", "-o", products / "libstock.a"])
    padding = products / "padding.s"
    padding.write_text('.text\n.balign 64\n.fill 211,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
    call([cc, "-c", padding, "-o", products / "padding.o"])
    for role, kernel in (("vive", "vive.o"), ("rust", "libstock.a")):
        for layout in INPUT["layouts"]:
            for marked, meter in ((True, "clock.o"), (False, "control.o")):
                objects = [products / (role + "-driver.o"), products / meter]
                if layout == "clock-padded":
                    objects.append(products / "padding.o")
                name = role + "-" + layout + ("" if marked else "-control")
                call([cc, *objects, products / kernel, "-ldl", "-lpthread", "-lm", "-o", products / name])
    return products


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("VIVE_DISJOINT_RANGE_CLOCK", ROOT / ".research-cache/benchmarks/disjoint-range-clock")))
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    p.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    a = p.parse_args()
    version = subprocess.check_output([a.rustc, "--version"], text=True).strip()
    if not version.startswith("rustc 1.88.0 "):
        p.error("the original get_disjoint_mut control requires rustc 1.88.0")
    print(prepare(a.cache.resolve(), a.cc, a.rustc, a.lake))
