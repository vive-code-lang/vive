"""Restore the original compiler treatments and build their checked two-cursor clients."""
import gzip
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from benchmarks.build import build_compiler, lake_for
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "sources.json").read_text())


def saved(name):
    with gzip.open(HERE / name, "rt") as src:
        return json.load(src)


def source_tree(args, role):
    """Restore the original Core sources without choosing a compiler executable."""
    spec = CONFIG["issuers"][role]
    if role in args.compilers:
        core = args.compilers[role]
    else:
        target = args.cache / "issuers" / spec["revision"]
        with issuer_lock(target):
            if not target.is_dir():
                if "shared_source" in spec:
                    from benchmarks.studies.core.checked_lanes.issuers import prepare
                    base = prepare(args.repo, args.cache / "public-sources", spec["shared_source"], source_only=True)
                elif "marker_source" in spec:
                    from benchmarks.studies.defradb.marker_issuers import source
                    base = source(args.repo, args.cache / "public-sources", spec["marker_source"])
                elif "regolith_source" in spec:
                    from benchmarks.studies.defradb.regolith_order.issuers import source_tree
                    base = source_tree(args, spec["regolith_source"])
                else:
                    base = prepare_core(args.repo, args.cache / "public-sources", spec["base"])
                with tempfile.TemporaryDirectory(dir=target.parent) as temporary:
                    tree = Path(temporary) / "source"
                    shutil.copytree(base.parent, tree, ignore=shutil.ignore_patterns(".lake"))
                    for patch in spec["patches"]:
                        data = lzma.decompress((HERE / "source" / (patch + ".patch.xz")).read_bytes())
                        apply_patch(tree, data, "--whitespace=nowarn")
                    tree.rename(target)
        core = target / "core"
    return core


def compiler(args, role, tool="nativeC"):
    core = source_tree(args, role)
    program = core / ".lake/build/bin" / tool
    if program.is_file():
        return core, program
    with issuer_lock(core / ".lake" / ("build-" + tool)):
        if not program.is_file():
            lake = lake_for(core, args.lake)
            if tool == "nativeC":
                build_compiler(core, lake)
            else:
                env = os.environ.copy()
                if os.path.dirname(lake):
                    env["PATH"] = str(Path(lake).resolve().parent) + os.pathsep + env["PATH"]
                subprocess.run([lake, "build", tool], cwd=core, env=env, check=True)
    return core, program


def operand(args, label):
    spec = CONFIG["exports"][label]
    tree = args.cache / "inputs" / label
    result = tree / spec["path"]
    with issuer_lock(tree):
        if not result.exists():
            if "public_source" in spec:
                for name in [spec["path"], *spec.get("trusted_modules", [])]:
                    restore_program(args.repo, spec["public_source"], name, tree)
            else:
                result.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(HERE / "source" / spec["retained_source"], result)
    return result


def standard_library(args, revision):
    tree = args.cache / "standard-libraries" / revision
    standard = tree / "core/std"
    with issuer_lock(tree):
        if not standard.is_dir():
            tree.mkdir(parents=True, exist_ok=True)
            archive(args.repo, revision, ["core/std"], tree)
    return standard


def native_client(args, role, cc):
    origin = "retained-c" if args.retained_c else "reissued"
    folder = args.cache / origin / role
    reference = saved("original-emissions.json.gz")["copies"][role]
    with issuer_lock(folder):
        if not (folder / "source.json").is_file():
            folder.mkdir(parents=True, exist_ok=True)
            if args.retained_c:
                headers = ["core/runtime/values.h", "core/runtime/allocation.h"]
                archive(args.repo, CONFIG["runtime_header_source"], headers, folder)
                runtime = folder / "core/runtime"
                for entry, contents in reference.items():
                    (folder / (entry + ".c")).write_text(contents)
            else:
                core, program = compiler(args, role)
                runtime = core / "runtime"
                for entry in reference:
                    argv = [program, "export", HERE / "source/copy-loops.vive", entry, "vive_copy_" + entry]
                    data = subprocess.check_output(argv, cwd=core)
                    if data != reference[entry].encode():
                        raise ValueError(f"{role} {entry} differs from the original emitted C")
                    (folder / (entry + ".c")).write_bytes(data)
            (folder / "source.json").write_text(json.dumps({"origin": origin, "runtime": str(runtime)}) + "\n")
        runtime = json.loads((folder / "source.json").read_text())["runtime"]
        executable = folder / (cc + "-cost")
        if not executable.is_file():
            argv = [getattr(args, "clang" if cc == "clang-18" else "gcc"), "-std=c11", "-O3", "-fPIC",
                    "-I", runtime, folder / "separate.c", folder / "shared.c", HERE / "source/copy_cost.c"]
            temp = executable.with_suffix(".building")
            subprocess.run([*argv, "-o", temp], check=True)
            temp.replace(executable)
    return executable
