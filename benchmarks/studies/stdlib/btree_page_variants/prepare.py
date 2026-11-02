"""Build the original flat, paged, online and recursive word-map clients."""
import argparse
from collections import defaultdict
import fcntl
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.footprints.objects import git_files, issuer_source

ACTORS = json.loads((HERE / "actors.json").read_text())
PAGE = Path("core/bench/btree-page-split")
ORDER = Path("core/bench/btree-order")


def originals():
    with gzip.open(HERE / "original.json.gz", "rt") as stream:
        return json.load(stream)


def stage(name, cache, repo):
    spec = ACTORS[name]
    source = cache / "sources" / name
    if (source / "source.json").is_file():
        return source
    revisions = defaultdict(list)
    for path, ref in spec["files"].items():
        if "git" in ref:
            revisions[ref["git"]].append(path)
        else:
            dest = source / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HERE / ref["retained"], dest)
    for revision, paths in revisions.items():
        git_files(repo, revision, paths, source)
    (source / "source.json").write_text(json.dumps(spec, indent=2) + "\n")
    return source


def checked(core, source, out, cc, input_path, entry, export, filename, program, defines):
    path = source / input_path
    unit = out / filename
    unit.write_bytes(subprocess.check_output([core / ".lake/build/bin/nativeC", "export", path, entry, export,
                                             "--trust-foreign-module", path]))
    subprocess.run([cc, "-std=c11", "-O3", "-march=x86-64-v3", "-DPROFILE", *defines,
                    "-I", core / "runtime", unit, source / PAGE / "word_host.c", "-o", out / program], check=True)


def stock(core, source, out, cc, rustc, kind):
    if kind == "online":
        subprocess.run([rustc, "--edition=2021", "-Copt-level=3", source / PAGE / "online_stock.rs",
                        "-o", out / "stock"], check=True)
        return
    src, program, flags = ((source / ORDER / "split_cost.rs", "rust", []) if kind == "packed"
                           else (source / PAGE / "online_recursive_stock.rs", "stock", ["-std=c11", "-DONLINE", "-I", core / "runtime"]))
    library = out / "stock.a"
    subprocess.run([rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
                    "-Ctarget-cpu=x86-64-v3", src, "-o", library], check=True)
    subprocess.run([cc, *flags, "-O3", "-march=x86-64-v3", "-DPROFILE", source / PAGE / "word_host.c",
                    library, "-ldl", "-lm", "-pthread", "-o", out / program], check=True)


def build(name, cache, repo, lake, cc, rustc):
    cache.mkdir(parents=True, exist_ok=True)
    spec = ACTORS[name]
    out = cache / "products" / name
    with (cache / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if (out / "products.json").is_file():
            return out
        source = stage(name, cache, repo)
        with (cache / (spec["issuer"] + ".lock")).open("a") as issuer_lock:
            fcntl.flock(issuer_lock, fcntl.LOCK_EX)
            core = issuer_source("btree-pages", spec["issuer"], cache / "issuers", repo)
            if not (core / ".lake/build/bin/nativeC").is_file():
                subprocess.run([lake, "build", "nativeC"], cwd=core, check=True)
        targets = {r["program"] for g in originals().values() for r in g["rows"] if r["actor"] == name}
        out.mkdir(parents=True, exist_ok=True)
        kind = spec["family"]
        if kind == "packed":
            if "flat-native" in targets:
                checked(core, source, out, cc, ORDER / "split_cost.vive", "split_word_map",
                        "vive_measure_map", "flat.c", "flat-native", [])
            if "pages-native" in targets:
                checked(core, source, out, cc, PAGE / "measure.vive", "page_split_word_map",
                        "vive_pages", "pages.c", "pages-native", ["-DPAGES"])
        elif "release" in targets:
            src, root, unit = (("online_words.vive", "recursive_word_map", "tree.c") if kind == "recursive"
                               else ("measure.vive", "online_split_word_map", "online.c"))
            checked(core, source, out, cc, PAGE / src, root, "vive_online", unit, "release", ["-DONLINE"])
        if targets & {"rust", "stock"}:
            stock(core, source, out, cc, rustc, kind)
        (out / "products.json").write_text(json.dumps(dict(source=spec["source"], issuer=spec["issuer"],
                                                            family=kind, programs=sorted(targets)), indent=2) + "\n")
    return out


def options(parser):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(".research-cache/bench-studies/btree-page-variants"))
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cc", default="/usr/bin/clang-18")
    parser.add_argument("--rustc", default="rustc")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("actor", choices=ACTORS)
    options(parser)
    parser.add_argument("--stage-only", action="store_true")
    args = parser.parse_args()
    if args.stage_only:
        print(stage(args.actor, args.cache.resolve(), args.repo.resolve()))
    else:
        print(build(args.actor, args.cache.resolve(), args.repo.resolve(), args.lake, args.cc, args.rustc))
