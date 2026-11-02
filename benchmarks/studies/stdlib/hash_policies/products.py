"""Build the four original map/set entry points and their ownership-matched controls."""

from contextlib import contextmanager
from pathlib import Path
import json
import posixpath
import re
import subprocess

from benchmarks.studies.defradb.fifo_build import git_archive

PROGRAM = "core/bench/hash-bound"
INITIAL = "7b4ae56ba7ddfd452511f8f3dd904bba23c0d757"
EARLIER = "3b650738939b776b148094f93852c18c9588da1b"
RESERVED = "e2d4c4c9cba33403ddbd9614c12e300fd54c1ab6"
CLANG = "39bd396ef99daee89c503553ebd7fe124d460aa3"
DENSE = "e69aebe32334e9d49e91baeb85ac93f337f751c1"
ISSUERS = {
    "initial": "4a39709fc5140f796d8203f99b87d8e119205030",
    "historical": "3b8caf05df0ef75fd1a87d5dcf408934c8f17f42",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
MODES = ("rotate_map", "constant_map", "rotate_set", "constant_set")
PHASES = {
    "initial": (INITIAL, {"vive": "initial", "rust": "rust"}),
    "capacity": (RESERVED, {"vive": "historical", "rust": "rust"}),
    "clang": (CLANG, {"vive": "historical", "std": "std", "boost_flat": "boost_flat"}),
    "dense": (DENSE, {"older_vive": "historical", "vive": "historical", "std": "std", "boost_flat": "boost_flat"}),
    "unification": (DENSE, {"historical": "historical", "before": "before", "after": "after",
                            "rust": "rust", "std": "std", "boost_flat": "boost_flat"}),
}
CORE_INPUTS = ("Vive", "Vive.lean", "NativeMain.lean", "runtime", "std/structural_keys.vive",
               "lean-toolchain", "lakefile.toml", "lake-manifest.json")
FLAGS = ["-O3", "-march=x86-64-v3"]


@contextmanager
def build_lock(cache):
    import fcntl
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "build.lock").open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def git_file(repo, revision, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{path}"])


def stage_program(repo, cache, phase, unified=False, revision=None):
    revision = revision or PHASES[phase][0]
    directory = cache / "sources" / revision / ("checked" if unified else "original")
    marker = directory / "source-revision"
    if marker.exists():
        return directory / PROGRAM
    pending = [f"{PROGRAM}/words.vive", f"{PROGRAM}/history.c"]
    if revision in (INITIAL, RESERVED, DENSE):
        pending.append(f"{PROGRAM}/stock.rs")
    if revision in (CLANG, DENSE):
        pending.append(f"{PROGRAM}/stock.cpp")
    visited = set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        data = git_file(repo, revision, path)
        if path.endswith(".vive"):
            for name in re.findall(rb"(?m)^import ([^\s]+\.vive)\s*$", data):
                pending.append(posixpath.normpath(posixpath.join(posixpath.dirname(path), name.decode())))
            if unified:
                data = re.sub(rb"(?m)^import storage[ \t]*\r?\n", b"", data)
        target = directory / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    marker.write_text(revision + "\n")
    return directory / PROGRAM


def compiler(args, role, *, build=True):
    supplied = getattr(args, role + "_core")
    if supplied:
        return supplied.resolve()
    revision = ISSUERS[role]
    directory = args.cache / "issuers" / revision
    core = directory / "core"
    if not (directory / "source-revision").exists():
        git_archive(args.repo, revision, directory, *("core/" + path for path in CORE_INPUTS))
        (directory / "source-revision").write_text(revision + "\n")
    if build and not (core / ".lake/build/bin/nativeC").is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
    return core


def version(tool):
    return subprocess.check_output([tool, "--version"], text=True).splitlines()[0]


def prepare(args, phase, modes):
    revision, arms = PHASES[phase]
    originals = stage_program(args.repo, args.cache, phase)
    programs = {}
    if "after" in arms:
        programs["after"] = stage_program(args.repo, args.cache, phase, unified=True)
    if "older_vive" in arms:
        programs["older_vive"] = stage_program(args.repo, args.cache, phase, revision=EARLIER)
    issuers = {role: compiler(args, role, build=not args.stage_only)
               for role in arms.values() if role in ISSUERS}
    if args.stage_only:
        return {}
    directory = args.cache / "products" / phase
    directory.mkdir(parents=True, exist_ok=True)
    stamp = directory / "build.json"
    config = {"source": revision, "issuers": {role: [ISSUERS[role], str(path)] for role, path in issuers.items()},
              "clang": version(args.cc), "flags": FLAGS}
    if "older_vive" in arms:
        config["older_source"] = EARLIER
    if "rust" in arms:
        rust_options = ["--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3"]
        if phase == "initial":
            rust_options.append("-Cpanic=abort")
        config["rust"] = {"version": version(args.rustc), "options": rust_options}
    if "std" in arms:
        config["clang++"] = version(args.cxx)
    previous = json.loads(stamp.read_text()) if stamp.exists() else {}
    cached = previous.get("options") == config
    available = set(previous.get("products", ())) if cached else set()
    if not cached and stamp.exists():
        stamp.unlink()
    products = {}
    for arm, role in arms.items():
        links = []
        if role == "rust":
            library = directory / "libstock.a"
            if not cached or not library.exists():
                subprocess.run([args.rustc, *rust_options, originals / "stock.rs", "-o", library], check=True)
            links = ([library, "-ldl", "-lm", "-pthread"] if phase == "initial"
                     else [library, "-ldl", "-lpthread", "-lm"])
        elif role in ("std", "boost_flat"):
            obj = directory / (role + ".o")
            if not cached or not obj.exists():
                macro = ["-DVIVE_BENCH_BOOST_FLAT"] if role == "boost_flat" else []
                subprocess.run([args.cxx, "-std=c++20", *FLAGS, *macro, "-c", originals / "stock.cpp",
                                "-o", obj], check=True)
            links = [obj, "-lstdc++"]
        for mode in modes:
            program = directory / f"{mode}-{arm}"
            if program.name not in available or not program.exists():
                flags = [args.cc, *FLAGS, "-std=c11", "-DPROFILE"]
                if role in issuers:
                    core = issuers[role]
                    source = programs.get(arm, originals)
                    emitted = directory / f"{mode}-{arm}.c"
                    with emitted.open("wb") as output:
                        subprocess.run([core / ".lake/build/bin/nativeC", "export", source / "words.vive",
                                        mode, "vive_history"], check=True, stdout=output)
                    inputs = [emitted, originals / "history.c"]
                    if role in ("before", "after"):
                        inputs.append(core / "runtime/runtime.c")
                    subprocess.run([*flags, "-I", core / "runtime", *inputs, "-o", program], check=True)
                else:
                    subprocess.run([*flags, "-DSTOCK_MODE=" + str(MODES.index(mode)),
                                    originals / "history.c", *links, "-o", program], check=True)
            available.add(program.name)
            products[mode, arm] = program
    stamp.write_text(json.dumps({"options": config, "products": sorted(available)}, indent=2) + "\n")
    return products
