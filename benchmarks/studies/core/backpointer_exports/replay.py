"""Issue the four original byte-move products and run their complete FFmpeg memory oracle."""
from pathlib import Path
import argparse
import csv
import json
import os
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, retained_product_cache

PARENT = "d2dc2c547026f87cf8a26179362b79c4ed7b7caa"
SELECTED = "a7cb461cc0c1fbec416d726299d1627b1eca7701"
PUBLIC_BASE = "f57f315639bdfcb476a3c0efde4c636620bd07b6"
PUBLIC_INPUTS = "c726ceaf3642c74742bd6357ca84a007c53e4e0a"
ORIGINAL = "49acd835ea51f475144b4378b32bec1932a3ba05"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def apply(tree, patch):
    apply_patch(tree, HERE / "source" / patch)


def issuers(repo, cache, supplied_parent, supplied_selected):
    if not supplied_parent:
        cache = retained_product_cache(cache, [(PARENT, HERE / "source/parent-issuer.patch")],
                                       cache / "issuers" / SELECTED)
    parent = supplied_parent or prepare_core(repo, cache, PARENT, base=PUBLIC_BASE,
                                             patch=HERE / "source/parent-issuer.patch")
    selected = supplied_selected
    if not selected:
        target = cache / "issuers" / SELECTED
        with issuer_lock(target):
            if not target.is_dir():
                with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                    tree = Path(temporary) / "source"
                    shutil.copytree(parent, tree / "core", ignore=shutil.ignore_patterns(".lake"))
                    apply(tree, "move-issuer.patch")
                    tree.rename(target)
        selected = target / "core"
    programs = []
    for core in (parent, selected):
        exe = core / ".lake/build/bin/nativeC"
        with issuer_lock(core):
            if not exe.is_file():
                subprocess.run(["lake", "build", "nativeC"], cwd=core, check=True, stdout=sys.stderr)
        programs.append(exe)
    return programs


def application(repo, cache):
    target = cache / "backpointer-inputs"
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                tree = Path(temporary) / "source"
                tree.mkdir()
                archive(repo, PUBLIC_INPUTS, ["core/runtime", "core/std", "core/bench/byte-windows/split-at.vive",
                        "ports/ffmpeg/avutil/backptr/backptr.vive", "ports/ffmpeg/avutil/backptr/controls.vive",
                        "ports/ffmpeg/avutil/backptr/check.c"], tree)
                apply(tree, "application-runtime.patch")
                operator = tree / "core/bench/byte-ranges/backptr.py"
                operator.parent.mkdir(parents=True)
                shutil.copyfile(HERE / "source/backptr.py", operator)
                tree.rename(target)
    return target / "core/bench/byte-ranges/backptr.py"


def stock_library(cache, source_archive, cc):
    target = cache / ("ffmpeg-" + FFMPEG)
    with issuer_lock(target):
        library = target / "build/libavutil/libavutil.a"
        if not library.is_file():
            target.mkdir(exist_ok=True)
            source = target / "source"
            if not source.is_dir():
                with tempfile.TemporaryDirectory(dir=target) as temporary:
                    stage = Path(temporary)
                    if not source_archive:
                        source_archive = stage / "upstream.tar.gz"
                        urllib.request.urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + FFMPEG, source_archive)
                    subprocess.run(["tar", "-xf", source_archive, "-C", stage], check=True)
                    next(path for path in stage.iterdir() if path.is_dir()).rename(source)
            build = target / "build"
            build.mkdir(exist_ok=True)
            with (target / "build.log").open("w") as log:
                subprocess.run([source / "configure", "--disable-autodetect", "--disable-everything",
                                "--disable-programs", "--disable-doc", "--disable-x86asm", "--cc=" + cc],
                               cwd=build, stdout=log, stderr=subprocess.STDOUT, check=True)
                subprocess.run(["make", "-j8", "libavutil/libavutil.a"], cwd=build, stdout=log,
                               stderr=subprocess.STDOUT, check=True)
    return library


def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(os.environ.get("VIVE_BENCH_REPO", ROOT)))
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/backpointer-exports")
    parser.add_argument("--parent-core", type=Path, help="prepared original parent Core")
    parser.add_argument("--selected-core", type=Path, help="prepared original selected Core")
    parser.add_argument("--avutil", type=Path, help="supplied FFmpeg 8.1.1 stock static library")
    parser.add_argument("--ffmpeg-archive", type=Path, help="cached matching FFmpeg Git source archive")
    parser.add_argument("--cc", default="gcc-13")
    parser.add_argument("--out", type=Path, help="retain both C/object products, oracles and issued commands")
    args = parser.parse_args()
    repo, cache = args.repo.resolve(), args.cache.resolve()
    parent, selected = issuers(repo, cache, args.parent_core, args.selected_core)
    program = application(repo, cache)
    library = args.avutil or stock_library(cache, args.ffmpeg_archive, args.cc)
    with tempfile.TemporaryDirectory(prefix="vive-backpointer-exports-") as temporary:
        work = args.out.resolve() if args.out else Path(temporary)
        work.mkdir(parents=True, exist_ok=True)
        # The original operator creates a new output directory for each run.
        with tempfile.TemporaryDirectory(dir=work) as stage:
            output = Path(stage) / "products"
            subprocess.run([sys.executable, program, "--parent", parent, "--current", selected,
                            "--avutil", library, "--cc", args.cc, "--out", output], check=True, stdout=sys.stderr)
            original, fresh = rows(HERE / "source/original.tsv"), rows(output / "products.tsv")
            commands = [json.loads(line) for line in (output / "commands.jsonl").read_text().splitlines()]
            oracles = [row["stdout"].strip() for row in commands if row["stage"] == "oracle"]
            report = {"original": ORIGINAL, "parent": PARENT, "selected": SELECTED, "ffmpeg": FFMPEG,
                      "observations": fresh, "original_observations": original, "equal_source_rows": sum(
                          old == new for old, new in zip(original, fresh, strict=True)),
                      "eight_generated_memmove_counts": [int(row[field]) for row in fresh
                          for field in ("parent_memmove_calls", "current_memmove_calls")],
                      "graded_oracles": oracles}
            if args.out:
                shutil.copytree(output, work / "products", dirs_exist_ok=True)
                (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            print(json.dumps(report))


if __name__ == "__main__":
    main()
