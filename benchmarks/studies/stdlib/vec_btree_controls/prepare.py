"""Reissue the checked historical programs with their actual Core compilers."""
import argparse
import fcntl
from functools import cache
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer


@cache
def read(name):
    with gzip.open(HERE / "source" / (name + ".json.gz"), "rt") as stream:
        return json.load(stream)


def compiler(cache_root, pin, lake):
    issuers = cache_root / "issuers"
    issuers.mkdir(parents=True, exist_ok=True)
    core = issuers / pin / "core"
    binary = core / ".lake/build/bin/nativeC"
    if not binary.is_file():
        with (issuers / (pin + ".lock")).open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not binary.is_file():
                core = stage_issuer(ROOT, core.parent, pin, read("issuer-patches"))
                subprocess.run([lake, "build", "nativeC", "vive"], cwd=core, check=True, stdout=sys.stderr)
    return core


def graph(cache_root, name):
    specification = read("source-graphs")
    spec = specification["graphs"][name]
    root = cache_root / "graphs" / name
    for relative, index in spec["files"].items():
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(specification["texts"][index])
    return root, spec


def issue(cache_root, name, lake):
    destination = cache_root / "issued" / name
    is_tree = name.startswith(("tree-", "spines-"))
    expected = ("map", "set") if is_tree else read("source-graphs")["graphs"][name]["roots"]
    if all((destination / (kind + ".c")).is_file() for kind in expected):
        return destination
    destination.mkdir(parents=True, exist_ok=True)
    with (destination / "issue.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if all((destination / (kind + ".c")).is_file() for kind in expected):
            return destination
        root, spec = graph(cache_root, name)
        issuer = compiler(cache_root, spec["issuer"], lake)
        binary = issuer / ".lake/build/bin/nativeC"
        env = os.environ | {"VIVE_STDLIB": str(root / "core/std")}
        for kind in expected:
            export = spec.get("exports", {}).get(kind, {})
            if is_tree:
                source = root / spec["roots"]["append"]
                args = ["append_word_" + kind, "vive_measure_" + kind, "--trust-foreign-module", source]
            else:
                source = root / spec["roots"][kind]
                args = [export.get("entry", "dedup_cost"), export.get("symbol", "vive_dedup_work")]
            text = subprocess.check_output([binary, "export", source, *args], env=env, text=True)
            (destination / (kind + "-pristine.c")).write_text(text)
            if not is_tree:
                # The historical Worker.lean pass found this checked apply_dedup symbol.
                worker = spec["workers"][kind]
                region = export.get("region", "xatu_dedup_region")
                text = text.replace(worker + "(", region + "(")
                text, count = re.subn(r"static inline (int|bool) " + region + r"\(",
                                      r"__attribute__((noinline)) \1 " + region + "(", text)
                if count != 2:
                    raise ValueError((name, kind, worker, "the original marked definition was not found"))
            temp = destination / (kind + ".tmp")
            temp.write_text(text)
            temp.replace(destination / (kind + ".c"))
    return destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    parser.add_argument("--graph", action="append", choices=sorted(read("source-graphs")["graphs"]))
    args = parser.parse_args()
    for name in args.graph or read("source-graphs")["graphs"]:
        issue(args.cache.resolve(), name, args.lake)


if __name__ == "__main__":
    main()
