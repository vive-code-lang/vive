"""Build the original UTF-8 measurement programs from frozen Core and driver sources."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
DATA = json.loads((HERE / "profiles.json").read_text())


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs)


def archive(repo, revision, paths, destination):
    destination.mkdir(parents=True)
    with subprocess.Popen(["git", "-C", repo, "archive", revision, "--", *paths],
                          stdout=subprocess.PIPE) as git:
        subprocess.run(["tar", "-xf", "-", "-C", destination], stdin=git.stdout, check=True)
        if git.wait():
            raise RuntimeError(f"Git could not export {revision} from {repo}")


def issuer(args, revision):
    target = args.cache / "issuers" / revision
    if not (target / "core/.lake/build/bin/nativeC").is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            archive(args.repo, revision, ["core"], tree)
            subprocess.run([args.lake, "build", "nativeC"], cwd=tree / "core", check=True)
            tree.rename(target)
    return target / "core"


def sources(args, actor):
    revision = actor["source"]
    target = args.cache / "inputs" / revision
    if not target.is_dir():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            paths = ["core/std", "core/bench/utf8-owned-bytes"]
            if actor["kind"] != "owner":
                paths.append("core/bench/utf8-mutate")
            archive(args.repo, revision, paths, tree)
            tree.rename(target)
    return target / "core/bench"


def build_actor(args, name, actor, versions, core):
    bench = sources(args, actor)
    target = args.cache / "actors" / name
    target.mkdir(parents=True, exist_ok=True)
    receipt = target / "build.json"
    inputs = {"actor": actor, "tools": versions}
    products = [target / "run"]
    if actor["kind"] == "owner":
        products.append(target / "check_owned")
    if receipt.is_file() and json.loads(receipt.read_text()) == inputs and all(p.is_file() for p in products):
        return target / "run"

    if actor["kind"] == "owner":
        study = bench / "utf8-owned-bytes"
        earlier = target / "earlier.vive"
        previous_utf8 = core / "std/utf8.vive"
        earlier.write_text((study / "raw.vive").read_text().replace(
            "../../std/utf8.vive", os.path.relpath(previous_utf8, target)))
        exports = [("owned", study / "measure.vive", "measure_text", "vive_text"),
                   ("raw", study / "raw.vive", "measure_raw", "vive_raw_now"),
                   ("before", earlier, "measure_raw", "vive_raw_before")]
        library, driver = "text", study / "measure.rs"
    else:
        study = bench / "utf8-mutate"
        if actor["kind"] == "append":
            exports = [("unit", study / "measure.vive", "measure_mutation", "vive_mutation")]
            library, driver = "append", study / "measure.rs"
        else:
            exports = [("unit", study / "search_region.vive", "search_region", "vive_search")]
            library, driver = "search", study / "search_regions.rs"

    c_flags = [args.cc, "-O3", "-march=x86-64-v3", "-std=c11", "-I", core / "runtime", "-c"]
    objects = []
    for label, source, entry, symbol in exports:
        unit = target / (label + ".c")
        with unit.open("w") as generated:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", source, entry, symbol,
                            "--trust-foreign-module", source], stdout=generated, check=True)
        obj = target / (label + ".o")
        subprocess.run([*c_flags, unit, "-o", obj], check=True)
        objects.append(obj)
    meter = target / "meter.o"
    subprocess.run([*c_flags, bench / "utf8-owned-bytes/meter.c", "-o", meter], check=True)
    objects.append(meter)
    links = []
    if actor["kind"] == "search":
        obj = target / "cpp.o"
        subprocess.run([args.cxx, "-std=c++20", "-stdlib=libstdc++", "-O3", "-march=x86-64-v3",
                        "-c", study / "search_cpp.cc", "-o", obj], check=True)
        objects.append(obj)
        links = ["-l", "stdc++"]
    subprocess.run(["ar", "rcs", target / f"lib{library}.a", *objects], check=True)
    rust = [args.rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3"]
    linkage = ["-L", target, "-l", f"static={library}", *links]
    subprocess.run([*rust, driver, *linkage, "-o", target / "run"], check=True)
    if actor["kind"] == "owner":
        subprocess.run([*rust, HERE / "check_owned.rs", *linkage, "-o", target / "check_owned"],
                       env=os.environ | {"VIVE_UTF8_OWNER_DRIVER": str(driver)}, check=True)
    receipt.write_text(json.dumps(inputs, indent=2) + "\n")
    return target / "run"


def options(parser):
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get(
        "VIVE_UTF8_MARKED_CACHE", ".research-cache/benchmarks/utf8-marked")))
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--cc", default=os.environ.get("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.environ.get("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.environ.get("RUSTC", "rustc"))
    parser.add_argument("--build-jobs", type=int, default=3, help="concurrent frozen compiler builds")


def prepare(args, names):
    args.cache = args.cache.resolve()
    versions = {name: output([getattr(args, name), "--version"]).splitlines()[0]
                for name in ("cc", "cxx", "rustc")}
    actors = {name: DATA["actors"][name] for name in sorted(names)}
    pins = sorted({actor["issuer"] for actor in actors.values()})
    with ThreadPoolExecutor(max_workers=args.build_jobs) as pool:
        cores = dict(zip(pins, pool.map(partial(issuer, args), pins), strict=True))
    return {name: build_actor(args, name, actor, versions, cores[actor["issuer"]])
            for name, actor in actors.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    parser.add_argument("--actor", action="append", choices=DATA["actors"])
    args = parser.parse_args()
    for name, executable in prepare(args, args.actor or DATA["actors"]).items():
        print(name, executable)
