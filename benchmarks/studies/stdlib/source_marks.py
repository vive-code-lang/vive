"""Restore a measured source graph and collect its original marked guest instructions."""
from contextlib import contextmanager
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "benchmarks/studies/core/footprints"))
from objects import git_files
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.text_program import direct_programs


def load(path):
    with gzip.open(path, "rt") as src:
        return json.load(src)


def apply(folder, patch):
    subprocess.run(["git", "apply", "--whitespace=nowarn", patch.resolve()], cwd=folder, check=True,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(folder.resolve())})


def source(repo, recipe, folder, patches):
    if not (folder / "ready").is_file():
        git_files(repo, recipe["base"], recipe["files"], folder)
        if recipe["patch"]:
            apply(folder, patches / recipe["patch"])
        (folder / "ready").touch()
    return folder


def arguments(parser, here):
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=Path(tempfile.gettempdir()) / ("vive-" + here.name))
    parser.add_argument("--raw", type=Path, help="retain every fresh counter, stdout and stderr")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--full", action="store_true", help="run every original frame and source treatment")
    parser.add_argument("--shipping", action="store_true")
    parser.add_argument("--regrade", action="store_true", help="read the original source-host actor observations")
    parser.add_argument("--case", type=int, help="zero-based input index in the retained original schedule")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent independent marked children")
    parser.add_argument("--cc", default=os.getenv("CC", "clang-18"))
    parser.add_argument("--cxx", default=os.getenv("CXX", "clang++-18"))
    parser.add_argument("--rustc", default=os.getenv("RUSTC"), help="Rust 1.88.0 used by the original marked controls")
    parser.add_argument("--lake", default=os.getenv("LAKE", "lake"))
    parser.add_argument("--before-core", type=Path)
    parser.add_argument("--after-core", type=Path)



def rust_188(supplied):
    candidates = [supplied] if supplied else [shutil.which("rustc"), "/usr/local/bin/rustc"]
    if not supplied and shutil.which("rustup"):
        tool = subprocess.run(["rustup", "which", "--toolchain", "1.88.0", "rustc"], capture_output=True, text=True)
        if tool.returncode == 0:
            candidates.insert(0, tool.stdout.strip())
    for candidate in dict.fromkeys(candidates):
        if candidate and shutil.which(str(candidate)):
            version = subprocess.check_output([candidate, "--version"], text=True).strip()
            if version.startswith("rustc 1.88.0 "):
                return candidate
    raise ValueError("the historical control requires Rust 1.88.0; select its rustc with --rustc")

def retained_rows(history):
    """Expose the original per-actor counters, process IDs, arguments and witnesses."""
    return [dict(stage=stage, **row) for stage, data in history.items() for row in data["rows"]]


def output(report, destination):
    text = json.dumps(report, indent=2) + "\n"
    if destination:
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(text)
    else:
        print(text, end="")


def observe(argv, tape, folder, name):
    folder.mkdir(parents=True, exist_ok=True)
    counter = folder / (name + ".callgrind")
    command = ["valgrind", "--tool=callgrind", "--instr-atstart=no", "--callgrind-out-file=" + str(counter), *argv]
    p = subprocess.run(command, input=tape, capture_output=True)
    (folder / (name + ".stdout")).write_bytes(p.stdout)
    (folder / (name + ".stderr")).write_bytes(p.stderr)
    if p.returncode:
        raise RuntimeError((name, p.returncode, p.stderr[-1500:]))
    count = int(re.search(rb"^totals: (\d+)$", counter.read_bytes(), re.M)[1])
    return p.stdout, count


def ordinary(argv, tape=None):
    p = subprocess.run(argv, input=tape, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stderr[-1500:]))
    return p.stdout

@contextmanager
def recorded_names(calls):
    """Keep the original argv[0] allocation size for each directly launched ELF."""
    with tempfile.TemporaryDirectory(prefix="mk-", dir="/tmp") as temporary:
        items = list(calls)
        names = direct_programs(Path(temporary), {i: (Path(argv[0]), size)
                                for i, (argv, size) in enumerate(items)})
        for i, (argv, _) in enumerate(items):
            argv[0] = str(names[i])
        yield
