"""Build the two historical structural-set renderers and the original native controls."""
import importlib.util
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from public_core import ROOT, git_files, run, value_compiler

REVISIONS = {
    "stock": "890b83c3fca094e27f3a068ed9e2498235c3391a",
    "candidate": "ba754bdd8f8a1c416304dfbd0ef7c8b24838e867",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
COLLECTIONS = "core/bench/owned-collections"
SHARED = "core/bench/owned-vector"
FLAGS = ["-O3", "-march=x86-64-v3"]
POLICIES = {"ordinary": [], "held-malloc": ["-fno-builtin-malloc"]}


def source(args, role):
    revision = REVISIONS[role]
    dest = args.cache / "sources" / revision
    if not (dest / "ready").is_file():
        git_files(args.repo, revision, ["core/std", COLLECTIONS, SHARED + "/driver.c",
                                       SHARED + "/alloc_audit.c"], dest)
        (dest / "ready").touch()
    return dest


def original_meter(args):
    src = source(args, "stock")
    spec = importlib.util.spec_from_file_location("original_collection_meter", src / COLLECTIONS / "run.py")
    meter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(meter)
    return meter


def controls(args):
    meter = original_meter(args)
    directory = args.cache / "controls"
    if not (directory / "environment.json").is_file():
        directory.mkdir(parents=True, exist_ok=True)
        os.environ.update(CC=str(args.cc), CXX=str(args.cxx), RUSTC=str(args.rustc))
        rust = run([args.rustc, "--version"]).strip()
        if not rust.startswith("rustc 1.88.0 "):
            raise ValueError(("original native control requires Rust 1.88.0", rust))
        meter.build(directory, True)
    return meter, directory


def provider(args, role):
    src = source(args, role)
    fixture = src / COLLECTIONS / "set.vive"
    core = value_compiler(args.repo, REVISIONS[role], args.cache, args.lake,
                          getattr(args, role + "_core"), ("nativeC",))
    directory = args.cache / "products" / role
    manifest = directory / "build.json"
    if manifest.exists():
        return directory, core, fixture, json.loads(manifest.read_text())
    directory.mkdir(parents=True, exist_ok=True)
    unit = directory / "set.c"
    unit.write_text(run([core / ".lake/build/bin/nativeC", "export", fixture, "set_run", "vive_owned_set"]))
    common = source(args, "stock") / SHARED
    run([args.cc, *FLAGS, "-std=c11", "-c", common / "alloc_audit.c", "-o", directory / "audit.o"])
    for name, flags in (("driver", []), ("audit-driver", ["-DOWNED_ALLOC_AUDIT=1"])):
        run([args.cc, *FLAGS, "-std=c11", "-DKERNEL=vive_owned_set", *flags, "-c", common / "driver.c",
             "-o", directory / (name + ".o")])
    for name, options in POLICIES.items():
        dest = directory / name
        dest.mkdir(exist_ok=True)
        obj = dest / "set.o"
        run([args.cc, *FLAGS, *options, "-std=c11", "-DVIVE_OBSERVE=0", "-I", core / "runtime",
             "-c", unit, "-o", obj])
        for suffix, objects in (("", ["driver.o"]), ("-audit", ["audit-driver.o", "audit.o"])):
            run([args.cc, *(directory / x for x in objects), obj, "-pthread", "-lm", "-ldl",
                 "-o", dest / ("set" + suffix)])
    record = dict(role=role, revision=REVISIONS[role], entry="set_run", symbol="vive_owned_set",
                  issued_bytes=unit.stat().st_size, clang=run([args.cc, "--version"]).splitlines()[0])
    manifest.write_text(json.dumps(record, indent=2) + "\n")
    return directory, core, fixture, record
