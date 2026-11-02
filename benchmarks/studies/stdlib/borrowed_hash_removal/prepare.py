"""Build the historical marked map/set clients and the four matched frozen controls."""

import fcntl
import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer

PINS = {
    "original": "224169b907dbce076cf9795de34240feb191de7a",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
ENTRY = {"map": ("removal_series", "remove_window_series", "remove_owned_series"),
         "set": ("removal_set_series", "set_take_window_series", "set_take_owned_series")}
SYMBOL = {"map": "vive_removal_series", "set": "vive_set_removal_series"}
FLAGS = ["-O3", "-march=x86-64-v3"]


def command(argv, **kwargs):
    return subprocess.run([str(x) for x in argv], check=True, **kwargs)


def core(args, edition):
    pin = PINS[edition]
    if args.issuer_root:
        return args.issuer_root / pin / "core"
    directory = args.cache / "issuers" / pin
    directory.parent.mkdir(parents=True, exist_ok=True)
    with (directory.parent / (pin + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        result = directory / "core"
        if not (result / ".lake/build/bin/nativeC").is_file():
            result = stage_issuer(args.repo, directory, pin, {})
            command([args.lake, "build", "nativeC"], cwd=result)
    return result


def source_tree(directory, kind, unified):
    with gzip.open(HERE / "source/graphs.json.gz", "rt") as stream:
        graph = json.load(stream)
    for name, blob in graph["roles"][kind]["files"].items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        text = graph["git_blobs"][blob]
        if unified and path.suffix == ".vive":
            text = re.sub(r"^import storage\s*\n", "", text, flags=re.M)
        path.write_text(text)
    return directory / "core/bench/packed-lookup"


def build(args, kind, edition, role):
    product = args.cache / "products" / kind / edition / role
    product.mkdir(parents=True, exist_ok=True)
    marked = product / "count"
    with (product / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if marked.is_file():
            return marked
        src = source_tree(product, kind, edition == "after")
        stem, window, copied = ENTRY[kind]
        symbol = SYMBOL[kind]
        provider = product / "provider.o"
        linker = args.cc
        libraries = []
        if role == "cpp":
            command([args.cxx, *FLAGS, "-std=c++20", "-c", src / (stem + ".cpp"), "-o", provider])
            linker = args.cxx
        elif role == "rust":
            symbol = "rust_removal" if kind == "map" else "rust_set_removal"
            rust = (HERE.parent / "xatu_collections/hash_controls.rs" if kind == "map"
                    else HERE / "source/set_control.rs")
            shutil.copyfile(ROOT / "core/bench/packed-lookup/controls.rs", product / "packed_controls.rs")
            shutil.copyfile(rust, product / rust.name)
            provider = product / "provider.a"
            command([args.rustc, "--edition=2021", "--crate-type=staticlib", "-O",
                     "-C", "target-cpu=x86-64-v3", product / rust.name, "-o", provider])
            libraries = ["-Wl,--gc-sections", "-ldl", "-lpthread", "-lm"]
        else:
            issuer = core(args, edition)
            entry = src / (stem + ".vive")
            generated = product / "provider.c"
            with generated.open("w") as stream:
                command([issuer / ".lake/build/bin/nativeC", "export", entry,
                         copied if role == "copied" else window, symbol, "--trust-foreign-module", entry],
                        stdout=stream)
            command([args.cc, *FLAGS, "-std=c11", "-I", issuer / "runtime", "-c", generated, "-o", provider])
        adapter = product / "fixture.o"
        command([args.cc, *FLAGS, "-std=c11", "-DENTRY=" + symbol, "-c", src / "fixture.c", "-o", adapter])
        for label, options in (("clock", []), ("count", ["-DCOUNT_REGION"])):
            driver = product / (label + ".o")
            command([args.cc, *FLAGS, "-std=c11", *options, "-c", HERE / "source" / (kind + "_driver.c"), "-o", driver])
            command([linker, driver, adapter, provider, *libraries, "-o", product / label])
    return marked
