#!/usr/bin/env python3
"""Relink one registered CABAC decoder against pre- and post-unification Core."""
import argparse
import ast
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import INVENTORY, clients


def source_graph(cache):
    original = cache / "sources/skip"
    tree = cache / "paired-source"
    inputs = [(original / "ports/ffmpeg" / directory, Path("ports/ffmpeg") / directory)
              for directory in ("h264_cabac", "h264_entropy")]
    inputs.append((cache / "sources/issuer/core/std", Path("core/std")))
    for directory, relative in inputs:
        (tree / relative).mkdir(parents=True, exist_ok=True)
        for path in directory.glob("*.vive"):
            content = "".join(line for line in path.read_text().splitlines(keepends=True)
                              if line.strip() != "import storage")
            (tree / relative / path.name).write_text(content)
    build = ast.parse((original / "ports/ffmpeg/h264_cabac/build.py").read_text())
    exports, = [ast.literal_eval(node.value) for node in build.body if isinstance(node, ast.Assign)
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "EXPORTS"]
    return tree / "ports/ffmpeg/h264_cabac", exports


def compile_provider(core, port, exports, out, before, header, cc, jobs):
    native = core / ".lake/build/bin/nativeC"
    def emit(item):
        module, proc = item
        root = port / (module + ".vive")
        if before:
            # The old frontend selects typed storage on the entry module.
            entry = port / ("entry-" + proc + ".vive")
            entry.write_text(f"import storage\nimport {root.name}\n")
            root = entry
        cfile = out / (proc + ".c")
        with cfile.open("w") as generated:
            subprocess.run([native, "export", root, proc, "vive_" + proc], stdout=generated, check=True)
        obj = cfile.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime",
                        "-include", header, "-c", cfile, "-o", obj], check=True)
        return obj
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        objects = list(pool.map(emit, exports))
    archive = out / "libvive_h264_cabac.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=Path("/tmp/vive-ffmpeg-cabac"))
    p.add_argument("--before-core", type=Path, required=True, help="built b5df8260c Core and runtime")
    p.add_argument("--after-core", type=Path, required=True, help="built c6014b6e7 Core and runtime")
    p.add_argument("--cc", default="clang")
    p.add_argument("--jobs", type=int, default=4)
    a = p.parse_args()
    cache = a.cache.resolve()
    source = cache / "sources/skip"
    header = source / "ports/ffmpeg/h264_cabac/h264_cabac_vive.h"
    build = cache / "products/skip/vive"
    port, exports = source_graph(cache)
    versions = {"before-unification": (a.before_core.resolve(), INVENTORY["compiler"]["base"]),
                "after-unification": (a.after_core.resolve(), INVENTORY["public_base"])}
    for name, (core, revision) in versions.items():
        out = cache / "products" / name
        out.mkdir(exist_ok=True, parents=True)
        start = time.monotonic()
        archive = compile_provider(core, port, exports, out, name == "before-unification", header, a.cc, a.jobs)
        programs, imports = clients(name, source, out, a.cc, build=build, provider=archive)
        row = {"provider": INVENTORY["providers"]["skip"], "compiler": revision, "ffmpeg": INVENTORY["ffmpeg"],
               "cc": subprocess.check_output([a.cc, "--version"], text=True).splitlines()[0],
               "programs": programs, "cabac_object_imports": imports, "exports": len(exports),
               "prepare_s": time.monotonic() - start}
        (out / "registered.json").write_text(json.dumps(row, indent=2) + "\n")
        print(f"{name}: {len(exports)} exports, {row['prepare_s']:.3f} s", flush=True)


if __name__ == "__main__":
    main()
