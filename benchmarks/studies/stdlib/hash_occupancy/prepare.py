"""Build the checked, Clang++ and Rust providers used by the prepared hash clients."""

import argparse
import fcntl
import gzip
import json
import os
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer


@cache
def data(name):
    with gzip.open(HERE / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def put(folder, name, text):
    path = folder / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def run(argv, **kwargs):
    subprocess.run([str(arg) for arg in argv], check=True, **kwargs)


def source_tree(cache_dir, revision):
    dest = cache_dir / "inputs" / revision
    dest.mkdir(parents=True, exist_ok=True)
    with (dest / "sources.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (dest / "complete").is_file():
            graphs = data("source-graphs")
            for name, blob in graphs["sources"][revision].items():
                put(dest, name, graphs["git_blobs"][blob])
            put(dest, "complete", revision + "\n")
    return dest


def compiler(args, revision):
    if args.issuer_root:
        return args.issuer_root / revision / "core/.lake/build/bin/nativeC"
    folder = args.cache / "issuers" / revision
    folder.parent.mkdir(parents=True, exist_ok=True)
    binary = folder / "core/.lake/build/bin/nativeC"
    with (folder.parent / (revision + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not binary.is_file():
            core = stage_issuer(args.repo, folder, revision, data("issuer-patches"))
            run([args.lake, "build", "nativeC"], cwd=core)
    return binary


def provider(args, role):
    programs = data("programs")
    spec = programs["providers"][role]
    out = args.cache / "providers" / role
    out.mkdir(parents=True, exist_ok=True)
    tree = source_tree(args.cache, spec["source"])
    target = out / ("provider.a" if spec["language"] == "rust" else "provider.o")
    if target.is_file():
        return target
    if spec["language"] == "vive":
        put(out, "adapter.c", programs["text"][spec["adapter"]])
        entry = put(out / "source", "workload.vive", programs["text"][spec["entry"]])
        if not (out / "core").exists():
            (out / "core").symlink_to(tree / "core", target_is_directory=True)
        with (out / "unit.c").open("wb") as unit:
            run([compiler(args, spec["issuer"]), "export", entry, spec["procedure"], spec["export"]],
                env=os.environ | {"VIVE_STDLIB": str(tree / "core/std")}, stdout=unit)
        runtime = source_tree(args.cache, spec["runtime"]) / "core/runtime"
        run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", runtime,
             "-c", out / "adapter.c", "-o", target])
    elif spec["language"] == "cpp":
        run([args.cxx, "-O3", "-march=x86-64-v3", "-std=c++20", "-stdlib=libstdc++",
             *spec["flags"], "-c", tree / spec["entry"], "-o", target])
    else:
        entry = put(out, spec["crate"] + ".rs", programs["text"][spec["entry"]])
        put(out, "word_hash.rs", (tree / spec["word_hash"]).read_text())
        run([args.rustc, "--edition=2021", "--crate-type=staticlib", "-O", "-C",
             "target-cpu=x86-64-v3", "--cfg", spec["crate"], entry, "-o", target])
    return target


def driver(args, role):
    programs = data("programs")
    spec = programs["drivers"][role]
    out = args.cache / "drivers" / role
    entry = put(out, spec["filename"], programs["text"][spec["entry"]])
    target = out / "driver.o"
    if not target.is_file():
        run([args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-c", entry, "-o", target])
    return target


def build_clocks(args, links, objects):
    drivers = {role: driver(args, role) for role in sorted({link["driver"] for link in links.values()})}
    outputs = {}
    for name, link in links.items():
        target = args.cache / "clocks" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file():
            order = [drivers[link["driver"]], objects[link["provider"]]]
            if link["layout"] == "adapter-first":
                order.reverse()
            run([args.cxx, "-stdlib=libstdc++", "-Wl,-u,prepare", *order,
                 "-ldl", "-lpthread", "-lm", "-o", target])
        outputs[name] = str(target)
    return outputs


def build_heap(args, roles, objects):
    programs = data("programs")
    out = args.cache / "heap"
    main = put(out, "fixed-capacity-memory.c", programs["text"][programs["heap_driver"]])
    cxx = put(out, "fixed-capacity-memory.cpp", programs["text"][programs["heap_cpp"]])
    run([args.cc, "-O2", "-std=c11", "-c", main, "-o", out / "driver.o"])
    run([args.cxx, "-O2", "-std=c++20", "-stdlib=libstdc++", "-c", cxx, "-o", out / "allocator.o"])
    wrappers = ["-Wl,--wrap=" + fn for fn in ("malloc", "calloc", "realloc", "free", "aligned_alloc", "posix_memalign")]
    products = {}
    for family, providers in roles.items():
        products[family] = {}
        for name, role in providers.items():
            target = out / role
            if not target.is_file():
                extras = [out / "allocator.o"] if name == "cpp" else []
                run([args.cxx, "-stdlib=libstdc++", *wrappers, out / "driver.o",
                     *extras, objects[role], "-ldl", "-lpthread", "-lm", "-o", target])
            products[family][name] = str(target)
    return products


def prepare(args):
    args.cache = args.cache.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    programs = data("programs")
    with (args.cache / "products.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        manifest = args.cache / "products.json"
        products = json.loads(manifest.read_text()) if manifest.is_file() else {}
        links = {key: link for key, link in programs["links"].items()
                 if not args.study or key.split("/")[0] in args.study}
        heap = {key: roles for key, roles in programs["heap"].items()
                if not args.study or "heap-" + key in args.study}
        roles = sorted({link["provider"] for link in links.values()} |
                       {role for group in heap.values() for role in group.values()})
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            objects = dict(zip(roles, pool.map(lambda role: provider(args, role), roles), strict=True))
        products.update(build_clocks(args, links, objects))
        if heap:
            products.setdefault("heap", {}).update(build_heap(args, heap, objects))
        manifest.write_text(json.dumps(products, indent=2) + "\n")
    return manifest


def products_for(cache_dir, explicit, study):
    manifest = explicit or cache_dir / "products.json"
    products = json.loads(manifest.read_text()) if manifest.is_file() else {}
    prepared = (study.removeprefix("heap-") in products.get("heap", {})
                if study.startswith("heap-") else any(key.startswith(study + "/") for key in products))
    if not explicit and not prepared:
        run([sys.executable, HERE / "prepare.py", "--cache", cache_dir, "--study", study])
        products = json.loads(manifest.read_text())
    return products


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/hash-occupancy")
    parser.add_argument("--study", action="append", choices=(*data("originals"), "heap-fixed", "heap-linked"))
    parser.add_argument("--issuer-root", type=Path, default=os.environ.get("VIVE_HASH_HISTORY_ISSUERS"),
                        help="existing historical compiler SDKs at <revision>/core")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)
    print(prepare(parser.parse_args()))


if __name__ == "__main__":
    main()
