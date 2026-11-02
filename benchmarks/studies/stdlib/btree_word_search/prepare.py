"""Build the four original checked B-tree search policies and counter clients."""
import argparse
import fcntl
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ORIGINAL = HERE / "original"
RESULTS = ORIGINAL / "results/word-search"
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.stable_retain.prepare import stage_issuer

sys.path.insert(0, str(ORIGINAL))
import variants


def journal():
    with gzip.open(RESULTS / "build.jsonl.gz", "rt") as stream:
        return [json.loads(line) for line in stream]


def build(repo, cache, lake, cc):
    cache.mkdir(parents=True, exist_ok=True)
    products = cache / "word-search"
    with (cache / "prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if products.is_dir():
            return products

        with gzip.open(HERE / "issuer-patches.json.gz", "rt") as stream:
            recipe = json.load(stream)
        core = stage_issuer(repo, cache / "issuer", next(iter(recipe)), recipe)
        compiler = core / ".lake/build/bin/nativeC"
        if not compiler.is_file():
            subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)

        records = journal()
        archive_sources = {r["argv"][-1]: r["stdout"] for r in records
                           if r["argv"][0] == "git" and "show" in r["argv"]}
        original_c = [r["stdout"] for r in records if r["argv"][0].endswith("/backend-bfab")]
        original_workers = [r["stdout"] for r in records if any(a.endswith("/Workers.lean") for a in r["argv"])]
        environment = json.loads((RESULTS / "environment.json").read_text())
        variants.CORE = core
        os.environ["CC"] = cc
        with tempfile.TemporaryDirectory(dir=cache, prefix="word-search-build-") as temporary:
            stage = Path(temporary)
            matched, output = stage / "matched", stage / "word-search"
            matched.mkdir()
            output.mkdir()
            # The original producer checks its uninstrumented binary arm against
            # the independent emitted baseline before it inserts any counters.
            (matched / "shared.c").write_text(original_c[0])
            flags = ["-O3", "-std=c11", "-march=x86-64-v3", "-I", core / "runtime"]
            for name, source in [("clock", ORIGINAL / "clock.c"), ("shared", matched / "shared.c")]:
                subprocess.run([cc, *flags, "-c", source, "-o", matched / (name + ".o")], check=True)
            subprocess.run([cc, matched / "clock.o", matched / "shared.o", "-pthread", "-ldl",
                            "-lm", "-o", matched / "shared"], check=True)

            emission = iter(original_c)
            mapping = iter(original_workers)
            with (output / "build.jsonl").open("w") as log:
                def invoke(argv, cwd=None, **fields):
                    argv = list(map(str, argv))
                    if argv[0] == "git":
                        if "show" in argv:
                            return archive_sources[argv[-1]]
                        return environment["source"] + "\n"
                    if argv[0] == "lake":
                        argv[0] = lake
                    text = subprocess.check_output(argv, cwd=cwd, text=True)
                    if argv[0] == str(compiler):
                        if text != next(emission):
                            raise ValueError(f"source-issued C differs from the recorded export: {argv[2]}")
                    if any(arg.endswith("/Workers.lean") for arg in argv):
                        if text != next(mapping):
                            raise ValueError(f"worker mapping differs from the recorded lowering: {text}")
                    log.write(json.dumps({"argv": argv, "stdout": text, **fields}) + "\n")
                    return text

                variants.prepare(output, matched, compiler, invoke)
            if (output / "counts.tsv").read_bytes() != (RESULTS / "counts.tsv").read_bytes():
                raise ValueError("the full 36-row counter output differs from the original")
            shutil.move(matched, output / "matched")
            output.rename(products)
    return products


def options(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(".research-cache/bench-studies/btree-word-search"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="gcc-13")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    options(parser)
    args = parser.parse_args()
    print(build(args.repo.resolve(), args.cache.resolve(), args.lake, args.cc))
