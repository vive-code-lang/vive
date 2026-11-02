"""Build the marked hash-map clients from their recorded source and linker inputs."""

from functools import cache
import fcntl
import gzip
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.hash_occupancy import prepare as clocks


@cache
def read(name):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def source_tree(cache_root, revision):
    directory = cache_root / "marked" / "inputs" / revision
    if not (directory / "complete").exists():
        graphs = read("source-graphs")
        common = clocks.data("source-graphs")["git_blobs"]
        for name, blob in graphs["sources"][revision].items():
            body = graphs["git_blobs"][blob] if blob in graphs["git_blobs"] else common[blob]
            clocks.put(directory, name, body)
        clocks.put(directory, "complete", revision + "\n")
    return directory


def provider(args, name):
    programs = read("programs")
    spec = programs["providers"][name]
    if "shared" in spec:
        return clocks.provider(args, spec["shared"])
    directory = args.cache / "marked" / "providers" / name
    target = directory / "provider.o"
    if target.exists():
        return target
    tree = source_tree(args.cache, spec["source"]) / "core"
    entry = clocks.put(directory / "source", "main.vive", programs["text"][spec["entry"]])
    for path, ref in spec.get("local_imports", {}).items():
        clocks.put(entry.parent, path, programs["text"][ref])
    if not (directory / "core").exists():
        (directory / "core").symlink_to(tree, target_is_directory=True)
    with (directory / "unit.c").open("wb") as unit:
        clocks.run([clocks.compiler(args, spec["issuer"]), "export", entry, spec["procedure"], spec["export"]],
                   env=os.environ | {"VIVE_STDLIB": str(tree / "std")}, stdout=unit)
    adapter = clocks.put(directory, "adapter.c", programs["text"][spec["adapter"]])
    runtime = source_tree(args.cache, spec["runtime"]) / "core/runtime"
    clocks.run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", runtime,
                "-c", adapter, "-o", target])
    return target


def driver(args, name):
    programs = read("programs")
    spec = programs["drivers"][name]
    directory = args.cache / "marked" / "drivers" / name
    target = directory / "driver.o"
    if not target.exists():
        source = clocks.put(directory, spec["filename"], programs["text"][spec["entry"]])
        clocks.run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", *spec["flags"], "-c", source, "-o", target])
    return target


def products(args, names):
    programs = read("programs")
    args.cache.mkdir(parents=True, exist_ok=True)
    targets = {}
    with (args.cache / "marked.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for name in sorted(names):
            spec = programs["actors"][name]
            target = args.cache / "marked" / "clients" / name
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                libraries = ["-l:" + library for library in spec["libraries"]]
                clocks.run([args.cc, "-Wl,-u,prepare", driver(args, spec["driver"]), provider(args, spec["provider"]),
                            "-Wl,--no-as-needed", *libraries, "-Wl,--as-needed", "-o", target])
            targets[name] = target
    return targets
