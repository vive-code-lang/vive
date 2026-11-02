"""Restore the measured clients and issue their native programs from public Git."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.build import build_compiler
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import issuer_lock, public_bytes

RECIPES = json.loads((HERE / "sources/recipes.json").read_text())
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
CPP = {"hash-storage": "capacity.cpp", "hash-resize": "resize.cpp",
       "hash-drain": "drain.cpp", "deque-drain": "deque.cpp"}


def stage_input(repo, cache, key):
    if key in FROZEN:
        spec = {"revision": FROZEN[key], "base": FROZEN[key], "paths": [
            "core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/runtime", "core/std",
            "core/lean-toolchain", "core/lakefile.lean", "core/lakefile.toml", "core/lake-manifest.json"]}
    else:
        spec = RECIPES["inputs"][key]
    target = cache / "sources" / key
    with issuer_lock(target):
        if (target / "source.json").is_file():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "source"
            patch = (HERE / "sources" / spec["patch"]).read_bytes() if "patch" in spec else b""
            if "extends" in spec:
                shutil.copytree(stage_input(repo, cache, spec["extends"]), tree)
                if patch:
                    apply_patch(tree, patch, "--whitespace=nowarn")
            else:
                tree.mkdir()
                entries = subprocess.check_output(
                    ["git", "-C", repo, "ls-tree", "-r", spec["base"], "--", *spec["paths"]], text=True)
                files = {path: fields.split()[0] for line in entries.splitlines()
                         for fields, path in (line.split("\t", 1),)}
                bodies = public_bytes(repo, {path: (spec["base"], path) for path in files})
                for path, body in bodies.items():
                    file = tree / path
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(body)
                    if files[path] == "100755":
                        file.chmod(0o755)
                if patch:
                    apply_patch(tree, patch, "--whitespace=nowarn")
            (tree / "source.json").write_text(json.dumps({"revision": spec["revision"], "base": spec["base"]}) + "\n")
            tree.rename(target)
    return target


def public_git_base(repo, revision, tree, metadata):
    subprocess.run(["git", "init", "-q", "--bare", metadata], check=True)
    common = subprocess.check_output(["git", "-C", repo, "rev-parse", "--path-format=absolute",
                                      "--git-common-dir"], text=True).strip()
    (metadata / "objects/info/alternates").write_text(str(Path(common) / "objects") + "\n")
    subprocess.run(["git", "--git-dir", metadata, "update-ref", "HEAD", revision], check=True)
    (tree / ".git").write_text("gitdir: " + str(metadata.resolve()) + "\n")


def issuer(repo, cache, key, lake, overrides):
    if key in overrides:
        return overrides[key].resolve()
    source = stage_input(repo, cache, key)
    with issuer_lock(source / "native"):
        core = source / "core"
        if not (core / ".lake/build/bin/nativeC").is_file():
            build_compiler(core, lake)
    return core


def client(repo, cache, role, compiler, lake, overrides):
    record = RECIPES["roles"][role]
    key = record["issuer"] if compiler == "historical" else compiler
    core = issuer(repo, cache, key, lake, overrides)
    target = cache / "clients" / role / compiler
    with issuer_lock(target):
        if (target / ".git").is_file():
            return target
        source = stage_input(repo, cache, record["program"])
        with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
            tree = Path(temporary) / "client"
            shutil.copytree(source, tree)
            if compiler in FROZEN:
                shutil.rmtree(tree / "core/runtime")
                shutil.copytree(core / "runtime", tree / "core/runtime")
            if compiler == "after":
                for program in (tree / "core/std").glob("*.vive"):
                    program.write_text(program.read_text().replace("import storage\n", ""))
            binaries = tree / "core/.lake/build/bin"
            binaries.mkdir(parents=True)
            (binaries / "nativeC").symlink_to(core / ".lake/build/bin/nativeC")
            metadata = cache / "git-base" / role / (compiler + ".git")
            metadata.parent.mkdir(parents=True, exist_ok=True)
            public_git_base(repo, RECIPES["inputs"][record["program"]]["base"], tree, metadata)
            (tree / "client.json").write_text(json.dumps({"program_revision": record["revision"],
                "compiler_revision": FROZEN.get(compiler, record.get("recorded_issuer",
                    RECIPES["inputs"][record["issuer"]]["revision"])),
                "issuer": str(core), "public_base": RECIPES["inputs"][record["program"]]["base"]}) + "\n")
            tree.rename(target)
    return target


def control_source(repo, cache, family):
    target = cache / "cpp"
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                tree = Path(temporary) / "cpp"
                shutil.copytree(HERE / "controls", tree)
                (tree / "capacity_region.cpp").write_bytes(subprocess.check_output(
                    ["git", "-C", repo, "show", FROZEN["before"] + ":core/bench/hash-storage/region/clock.cpp"]))
                tree.rename(target)
    return target / CPP[family]


def programs(repo, cache, role, compiler, kind, args, overrides):
    target = cache / "actors" / role / compiler / kind
    with issuer_lock(target):
        if (target / "environment.json").is_file():
            return target
        source = client(repo, cache, role, compiler, args.lake, overrides)
        family = RECIPES["roles"][role]["family"]
        # The original client generates relative imports. Stage at the final depth.
        pending = Path(tempfile.mkdtemp(prefix="." + kind + "-", dir=target.parent))
        pending.rmdir()
        command = [sys.executable, "-I", "-S", HERE / "actors.py", source, family, kind, pending]
        if compiler == "before":
            command.extend(["--cpp", control_source(repo, cache, family)])
        if compiler == "after":
            command.append("--unified")
        env = dict(os.environ, CC=args.cc, CXX=args.cxx, RUSTC=args.rustc)
        try:
            subprocess.run(command, env=env, check=True, stdout=sys.stderr)
            pending.rename(target)
        finally:
            if pending.exists():
                shutil.rmtree(pending)
    return target


def sampler(repo, cache):
    spec = RECIPES["sampler"]
    target = cache / "sampler" / spec["path"]
    with issuer_lock(target):
        if not target.is_file():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(public_bytes(repo, {"clock": (spec["public_base"], spec["path"])})["clock"])
    return target
