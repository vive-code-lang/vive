"""Reissue the original BinaryHeap lifecycle programs and both historical link orders."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.studies.stdlib.vectors.octet_instructions.prepare import storage_input
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from model import LAYOUTS

PANELS = json.loads((HERE / "panels.json").read_text())
STORAGE = PANELS["storage-three-arm"]["public_source"]
ISSUERS = {
    "storage": "452c50e8e22f00343a8b2399a4866843bf5066a6",
    "drain": "aa6021b9c99acabad89a5cb732ed0d0f6b22077e",
    "base": "75888df90246ffdc046e7697d1ec7f1a38b68503",
    "opt": "d54d0343623a650874c4b75079bea2ef64204e67",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
CC_FLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]
CPP_FLAGS = ["-O3", "-std=c++20", "-march=x86-64-v3"]
RUST_FLAGS = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3",
              "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort"]
KEYS = {
    "descending": ("  sub tag 0 tag\n", "0ULL - ({})", "{}.wrapping_neg()"),
    "mixed": ("  mul tag tag 11400714819323198485\n", "({}) * 11400714819323198485ULL",
              "{}.wrapping_mul(11400714819323198485)"),
    "repeated": ("  and tag tag 31\n", "({}) & 31ULL", "{} & 31"),
}


def execute(command, **options):
    return subprocess.run([str(s) for s in command], check=True, **options)


def change_keys(bench, shape):
    extra, cpp, rust = KEYS[shape]
    for name, old, replacement in (
        ("workload.vive", "  add tag tag 97\n", "  add tag tag 97\n" + extra),
        ("clock.cpp", "i * 2654435761 + 97", cpp.format("i * 2654435761 + 97")),
        ("clock.rs", "(i as u64).wrapping_mul(2654435761).wrapping_add(97)",
         rust.format("(i as u64).wrapping_mul(2654435761).wrapping_add(97)")),
    ):
        source = bench / name
        source.write_text(source.read_text().replace(old, replacement))


def sources(args, panel, shape, variant):
    revision = PANELS[panel]["public_source"]
    family = "heap-drain" if panel == "drain" else "heap-storage"
    target = args.cache / "sources" / f"{revision}-{shape}-{variant}"
    bench = Path("core/bench") / family
    clock = Path("core/bench/owned-vector")
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as folder:
                staged = Path(folder) / "source"
                staged.mkdir()
                archive(args.repo, revision, ["core/std", str(bench / "workload.vive"), str(bench / "clock.rs"),
                        str(clock / "driver.c"), str(clock / "alloc_audit.c"),
                        "core/bench/btree-into/sample_clear.py"], staged)
                if family == "heap-storage":
                    archive(args.repo, STORAGE, [str(bench / "clock.cpp")], staged)
                else:
                    shutil.copy2(HERE / "drain.cpp", staged / bench / "clock.cpp")
                if variant == "path":
                    apply_patch(staged, (HERE / "two-pass.patch").read_bytes())
                if shape in KEYS:
                    change_keys(staged / bench, shape)
                staged.rename(target)
    return target, target / bench


def issuer(args, role):
    supplied = getattr(args, role + "_core", None)
    options = {"base": ISSUERS["base"], "patch": HERE / "resident-issuer.patch"} if role == "opt" else {}
    core = supplied or prepare_core(args.repo, args.issuer_cache, ISSUERS[role], **options)
    binary = core / ".lake/build/bin/nativeC"
    with issuer_lock(core / ".lake/build/heap-clock-nativeC"):
        if not binary.is_file():
            execute([args.lake, "build", "nativeC"], cwd=core)
    return core


def build(args, panel, shape, variant, role):
    source, bench = sources(args, panel, shape, variant)
    clock = source / "core/bench/owned-vector"
    family = "drain" if panel == "drain" else "storage"
    stem = "drain" if family == "drain" else "heap"
    key = (family + "-" + shape) if role in ("rust", "cpp") else (source.name + "-" + role)
    target = args.cache / "products" / key / role
    with issuer_lock(target):
        if (target / "build.json").is_file():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as folder:
            product = Path(folder) / "product"
            product.mkdir()
            link = args.cxx if role == "cpp" else args.cc
            core = None
            if role == "cpp":
                obj = product / "cpp.o"
                execute([args.cxx, *CPP_FLAGS, "-c", bench / "clock.cpp", "-o", obj])
            elif role == "rust":
                obj = product / "rust.a"
                rustc = args.rustc or execute(["rustup", "which", "--toolchain", "1.88.0", "rustc"],
                                              capture_output=True, text=True).stdout.strip()
                execute([rustc, *RUST_FLAGS, bench / "clock.rs", "-o", obj])
            else:
                core = issuer(args, family if role == "historical" else role)
            entry = storage_input(source, bench / "workload.vive", product, role == "after") if core else None
            audit = product / "audit.o"
            execute([args.cc, *CC_FLAGS, "-c", clock / "alloc_audit.c", "-o", audit])
            for payload in ("word", "owner"):
                kind = stem + "_" + payload
                symbol = ("vive_" if core else "run_") + kind
                if core:
                    unit, obj = product / (kind + ".c"), product / (kind + ".o")
                    with unit.open("wb") as out:
                        execute([core / ".lake/build/bin/nativeC", "export", entry, kind, symbol],
                                stdout=out)
                    execute([args.cc, *CC_FLAGS, "-I", core / "runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", obj])
                driver = product / (kind + "-driver.o")
                execute([args.cc, *CC_FLAGS, "-DKERNEL=" + symbol, "-c", clock / "driver.c", "-o", driver])
                for layout, objects in zip(LAYOUTS, ((driver, obj), (obj, driver))):
                    execute([link, "-Wl,-u," + symbol, *objects, "-pthread", "-lm", "-ldl",
                             "-o", product / f"{kind}-{layout}"])
                ad = product / (kind + "-audit-driver.o")
                execute([args.cc, *CC_FLAGS, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", "-c",
                         clock / "driver.c", "-o", ad])
                execute([link, ad, audit, obj, "-pthread", "-lm", "-ldl", "-o", product / (kind + "-audit")])
            meta = {"source": PANELS[panel]["public_source"], "variant": variant if core else "native",
                    "shape": shape, "role": role, "issuer": ISSUERS[family if role == "historical" else role] if core else None,
                    "compiler": execute([link, "--version"], capture_output=True, text=True).stdout.splitlines()[0],
                    "rust": execute([rustc, "--version"], capture_output=True, text=True).stdout.strip() if role == "rust" else None,
                    "link_orders": list(LAYOUTS), "clock": str(clock.relative_to(source) / "driver.c")}
            (product / "build.json").write_text(json.dumps(meta, indent=2) + "\n")
            product.rename(target)
    return target


def arguments(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/heap-clocks")
    parser.add_argument("--issuer-cache", type=Path)
    for name in ISSUERS:
        parser.add_argument("--" + name + "-core", type=Path, help="prepared " + name + " Core SDK")
    parser.add_argument("--lake", default=os.environ.get("VIVE_BENCH_LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC"), help="Rust compiler (default: rustup 1.88.0)")
