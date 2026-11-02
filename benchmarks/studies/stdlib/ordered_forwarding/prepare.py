"""Build the four frozen Core traversal products, Rust controls and Clang++ std::map."""
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, retained_product_cache

SOURCES = json.loads((HERE / "sources.json").read_text())
CFLAGS = ["-std=c11", "-O3", "-march=x86-64-v3"]


def run(command, **kwargs):
    return subprocess.run(command, check=True, **kwargs)


def issuer(repo, cache, name, lake):
    item = SOURCES["issuers"][name]
    patch = HERE / item["patch"] if "patch" in item else None
    core = prepare_core(repo, cache, item["revision"], base=item.get("base"), patch=patch)
    with issuer_lock(core.parent):
        if not (core / ".lake/build/bin/nativeC").is_file():
            run([lake, "build", "nativeC"], cwd=core)
    return core


def library(repo, cache, kind):
    destination = cache / "sources" / kind
    if destination.is_dir():
        return destination
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        tree = Path(temporary) / "source"
        archive(repo, SOURCES["source_base"], ["core/std", "core/bench/btree-iteration"], tree)
        patches = ["prebuilt.patch"] if kind == "prior" else ["prebuilt.patch", "endpoints.patch"]
        for patch in patches:
            run(["git", "apply", HERE / patch], cwd=tree,
                env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tree.parent)})
        tree.rename(destination)
    return destination


def emit_projection(core, tree, directory, kind):
    fixture = tree / "core/bench/btree-iteration"
    entry, marker, shift = ("map_trace", "BTreeKeys", "16") if kind == "keys" else ("set_trace", "BTreeValues", "32")
    body = (fixture / "projection.vive.in").read_text()
    for name, value in {"ENTRY": entry, "GROUP": kind, "MARKER": marker, "SHIFT": shift,
                        "WORD_MAP": os.path.relpath(fixture / "word_map.vive", directory)}.items():
        body = body.replace(f"@{name}@", value)
    source = directory / (kind + ".vive")
    source.write_text(body)
    unit = directory / (kind + "-unit.c")
    with unit.open("w") as generated:
        run([core / ".lake/build/bin/nativeC", "export", source, entry, "vive_" + entry], stdout=generated)
    return unit


def compile_adapter(core, directory, kind, unit, cc):
    binding = SOURCES["workers"]
    adapter = (HERE / "prebuilt-adapter.c").read_text()
    for name, value in {"UNIT_C": unit.name, "TREE_TYPE": binding["type"], "BUILD_WORD_TREE": binding["build"],
                        "REPLAY_PROJECTION": binding["traverse"], "DROP_WORD_TREE": binding["drop"]}.items():
        adapter = adapter.replace(name, value)
    src = directory / (kind + ".c")
    src.write_text(adapter)
    obj = directory / (kind + ".o")
    run([cc, *CFLAGS, "-I", core / "runtime", "-c", src, "-o", obj])
    return obj


def checked(core, tree, directory, kind, cc):
    unit = emit_projection(core, tree, directory, kind)
    return compile_adapter(core, directory, kind, unit, cc)


def cpp_control(directory, kind, cxx):
    obj = directory / (kind + ".o")
    flags = ["-DVIVE_TREE_VALUES"] if kind == "values" else []
    run([cxx, "-std=c++20", "-O3", "-march=x86-64-v3", "-stdlib=libstdc++", *flags,
         "-c", HERE / "std-map-traversal.cpp", "-o", obj])
    return obj


def rust_control(tree, directory, kind, rust):
    stock = (HERE / "prebuilt-stock.rs").read_text()
    stock = stock.replace("TRACE_RS", str(tree / "core/bench/btree-iteration/trace.rs"))
    src = directory / (kind + ".rs")
    src.write_text(stock.replace("MODE", "2" if kind == "keys" else "3"))
    archive = directory / (kind + ".a")
    run([rust, "--edition=2021", "--crate-type=staticlib", "-O", "-C", "target-cpu=x86-64-v3",
         src, "-o", archive])
    return archive


def build(repo, cache, lake, cc, cxx, rust):
    patches = [(item["revision"], HERE / item["patch"]) for item in SOURCES["issuers"].values() if "patch" in item]
    cache = retained_product_cache(cache, patches, cache / "projections")
    out = cache / "projections"
    with issuer_lock(out):
        if (out / "build.json").is_file():
            return out
        cores = {name: issuer(repo, cache, name, lake) for name in SOURCES["issuers"]}
        trees = {name: library(repo, cache, name) for name in ("prior", "endpoints")}
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            product = Path(temporary)
            with gzip.open(HERE / "fixtures.json.gz", "rt") as stream:
                inputs = json.load(stream)
            for kind, fixture in inputs.items():
                (product / (kind + ".input")).write_text(fixture["input"])
                (product / (kind + ".bin")).write_bytes(bytes.fromhex(fixture["frame"]))
            clock = product / "clock.o"
            run([cc, *CFLAGS, "-c", HERE / "prebuilt-clock.c", "-o", clock])
            products = {}
            for role, config in SOURCES["roles"].items():
                directory = product / role
                directory.mkdir()
                for kind in inputs:
                    link = [cc, "-Wl,-u,phase_prepare"]
                    libraries = ["-ldl", "-lpthread", "-lm"]
                    if role == "cpp":
                        obj = cpp_control(directory, kind, cxx)
                        link, libraries = [cxx, "-stdlib=libstdc++", "-Wl,-u,phase_prepare"], []
                    elif role.startswith("rust-"):
                        obj = rust_control(trees[config["library"]], directory, kind, rust)
                    else:
                        obj = checked(cores[config["issuer"]], trees[config["library"]], directory, kind, cc)
                    for layout, objects in (("driver-first", (clock, obj)), ("adapter-first", (obj, clock))):
                        exe = directory / (kind + "-" + layout)
                        run([*link, *objects, *libraries, "-o", exe])
                        addresses = {row.split()[-1]: int(row.split()[0], 16)
                                     for row in subprocess.check_output(["nm", "-n", exe], text=True).splitlines()
                                     if row.endswith((" T phase_prepare", " T main"))}
                        if (addresses["phase_prepare"] > addresses["main"]) != (layout == "driver-first"):
                            raise ValueError(f"{role}/{kind}/{layout} linked the driver and adapter in the wrong order")
                        for calls in (1, 3):
                            raw = subprocess.check_output([exe, product / (kind + ".input"),
                                product / (kind + ".bin"), str(calls)], text=True)
                            repeats, size, elapsed, cpu = map(int, raw.split())
                            if (repeats, size) != (calls, 3888) or min(elapsed, cpu) <= 0:
                                raise ValueError(f"{exe} returned {raw!r}")
                        products[f"{role}/{kind}/{layout}"] = addresses
            tools = {name: subprocess.check_output([tool, "--version"], text=True).splitlines()[0]
                     for name, tool in (("cc", cc), ("cxx", cxx), ("rust", rust))}
            (product / "build.json").write_text(json.dumps({"sources": SOURCES, "tools": tools,
                "products": products, "complete_frame_bytes": 3888, "checks_per_product": 2}, indent=2) + "\n")
            product.rename(out)
    return out


def defaults():
    return (os.environ.get("LAKE", "lake"), os.environ.get("CC", "clang-18"),
            os.environ.get("CXX", "clang++-18"), os.environ.get("RUSTC", "rustc"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_ORDERED_FORWARDING_CACHE", ".research-cache/benchmarks/ordered-forwarding")))
    args = parser.parse_args()
    print(build(args.repo.resolve(), args.cache.resolve(), *defaults()))
