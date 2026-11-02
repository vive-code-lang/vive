"""Build one original string stage and GNU std::string with timed and marker-count controls."""
from functools import cache
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.vectors.append_layouts import PACKED_PARENT, SUBJECTS
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core


@cache
def history(family):
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        return json.load(stream)[family]


def build(repo, cache, family):
    original = history(family)
    source_revision, issuer_revision = original["source"], original["issuer"]
    out = cache / (family + "-clock")
    with issuer_lock(out):
        if (out / "build.json").is_file():
            return out
        core = prepare_core(repo, cache, issuer_revision)
        with issuer_lock(core.parent):
            if not all((core / ".lake/build/bin" / name).is_file() for name in ("vive", "nativeC")):
                subprocess.run([os.environ.get("LAKE", "lake"), "build", "vive", "nativeC"], cwd=core, check=True)
        tree = cache / (family + "-source")
        entry = SUBJECTS[family][1]
        archive(repo, PACKED_PARENT if family == "packed" else source_revision,
                ["core/std", str(entry.parent)], tree)
        if family == "packed":
            subprocess.run(["git", "apply", HERE.parent / "packed-append.patch"], cwd=tree,
                           env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tree.parent)}, check=True)
        source = tree / entry
        checked = subprocess.check_output([core / ".lake/build/bin/vive", "check", source], text=True).strip()
        cc, cxx = os.environ.get("CC", "clang-18"), os.environ.get("CXX", "clang++-18")
        cflags = ["-O3", "-march=x86-64-v3", "-std=c11"]
        with tempfile.TemporaryDirectory(dir=cache) as temporary:
            product = Path(temporary)
            unit = product / "unit.c"
            generated = subprocess.check_output([core / ".lake/build/bin/nativeC", "export", source,
                "measure_mutation", "vive_append", "--trust-foreign-module", source], text=True)
            unit.write_text(generated.strip() + "\n")
            objects = {"vive": (unit, []), "clock": (HERE / "clock.c", []),
                       "control": (HERE / "clock.c", ["-DAPPEND_CONTROL"]),
                       "vive-driver": (HERE / "driver.c", ["-DVIVE_APPEND"]),
                       "cpp-driver": (HERE / "driver.c", ["-DCPP_APPEND"]),
                       "capacity-driver": (HERE / "driver.c", ["-DCPP_APPEND", "-DCPP_CAPACITY"])}
            for name, (src, flags) in objects.items():
                subprocess.run([cc, *cflags, *flags, "-I", core / "runtime", "-c", src,
                                "-o", product / (name + ".o")], check=True)
            subprocess.run([cc, "-c", HERE / "padding.s", "-o", product / "padding.o"], check=True)
            subprocess.run([cxx, "-std=c++20", "-stdlib=libstdc++", "-O3", "-march=x86-64-v3",
                            "-c", HERE / "append.cc", "-o", product / "cpp.o"], check=True)
            checks, bindings = {}, {}
            for role in ("vive", "cpp"):
                for layout in original["config"]["layouts"]:
                    name = role + "-" + layout
                    for marker in ("clock", "control"):
                        exe = product / (name if marker == "clock" else name + "-control")
                        linked = [product / (role + "-driver.o"), product / (marker + ".o")]
                        if layout == "clock-padded":
                            linked.append(product / "padding.o")
                        linked.append(product / (role + ".o"))
                        libs = ["-ldl", "-pthread", "-lm"] if role == "vive" else []
                        subprocess.run([cc if role == "vive" else cxx, *linked, *libs, "-o", exe], check=True)
                        if marker == "clock":
                            bindings[name] = {line.split()[-1]: int(line.split()[0], 16) for line in
                                subprocess.check_output(["nm", "-n", exe], text=True).splitlines()
                                if line.endswith((" T text_meter", " T " + role + "_append", " T main"))}
                        else:
                            results = []
                            for i, args in enumerate(original["config"]["case_args"]):
                                raw = subprocess.check_output([exe, *map(str, args), "1"], text=True)
                                digest, marks = map(int, raw.split())
                                if (digest, marks) != (original["digests"][str(i)], 1):
                                    raise ValueError(f"{name} returned {raw!r} for {args}")
                                results.append(digest)
                            checks[name] = results
                first = bindings[role + "-clock-first"][role + "_append"]
                padded = bindings[role + "-clock-padded"][role + "_append"]
                if padded <= first:
                    raise ValueError(f"{role} did not move across the padding object")
            probe = product / "cpp-capacity"
            subprocess.run([cxx, product / "capacity-driver.o", product / "control.o", product / "cpp.o",
                            "-o", probe], check=True)
            capacities = {}
            for i, args in enumerate(original["config"]["case_args"]):
                result = subprocess.run([probe, *map(str, args), "1"], capture_output=True, text=True, check=True)
                if list(map(int, result.stdout.split())) != [original["digests"][str(i)], 1]:
                    raise ValueError(f"capacity probe disagrees for {args}")
                capacities[original["config"]["labels"][i]] = list(map(int, result.stderr.split()))
            tools = {k: subprocess.check_output([v, "--version"], text=True).splitlines()[0]
                     for k, v in (("cc", cc), ("cxx", cxx))}
            (product / "build.json").write_text(json.dumps({"source": source_revision, "issuer": issuer_revision, "checked": checked,
                "tools": tools, "controls": checks, "symbols": bindings, "initial_final_cpp_capacity": capacities}, indent=2) + "\n")
            product.rename(out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=SUBJECTS, default="packed-parent", nargs="?")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/octet-append-history")
    args = parser.parse_args()
    print(build(args.repo.resolve(), args.cache.resolve(), args.family))
