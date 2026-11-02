"""Invoke each original hash producer against an explicitly selected Core executable."""
import importlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def main():
    core, issuer, out = map(Path, sys.argv[1:4])
    variant = sys.argv[4]
    bench = core / "bench"
    bins = issuer / ".lake/build/bin"
    sys.path.insert(0, str(core))
    if variant in ("borrowed", "entry", "composed"):
        original = importlib.import_module("bench.algorithms.measure")
        if variant == "borrowed":
            source, kinds = bench / "borrowed-hash", ("borrowed_map", "borrowed_set")
        else:
            source, kinds = bench / "map-entry", ("entry_hits", "entry_misses")
        original.build(out, bins, source, kinds)
    elif variant.startswith("read-"):
        original = module(bench / "owned-collections/set-diagnostics/measure.py", "read_set")
        prior = core / "std/previous-set.vive"
        for order in ("ordered", "mixed"):
            original.compile_order(out, order, prior)
    else:
        source = bench / "owned-collections"
        sys.path.insert(0, str(source))
        original = module(source / "run.py", "original_set")
        original.KINDS = ("set",)
        producer_run = original.run

        def with_built_compiler(*argv, **kwargs):
            if argv[:3] == ("lake", "build", "nativeC"):
                return
            return producer_run(*argv, **kwargs)

        original.run = with_built_compiler
        original.build(out, False)
    print(json.dumps({"variant": variant, "products": sorted(p.name for p in out.iterdir() if p.is_file() and os.access(p, os.X_OK))}))


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.stderr:
            print(exc.stderr, file=sys.stderr)
        raise
