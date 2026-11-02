"""Build the original exact-reserve, geometric and sparse ring programs."""
import importlib.util
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from public_core import ROOT, git_files, run, value_compiler

EXACT = "2eaa5b63ff09ff529328eb8ecb428ec5a1db8329"
EARLY = "aaf0e9e22bf7ec7eeb587e323d66f996aaeee549"
SPARSE = "c058616fea3232b2b5b138d125a70083b4aafb72"
LATE = "8c1d0610528242310cd3cc1c2604606319054685"
PRIOR_EXACT = "bd4061dc574d492f3923b9fd36eb8d837de210ed"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
STAGES = {
    "exact": (EXACT, EARLY, EARLY, EXACT),
    "sparse": (SPARSE, LATE, PRIOR_EXACT, SPARSE),
    "before": (BEFORE, BEFORE, None, SPARSE),
    "after": (AFTER, AFTER, None, SPARSE),
}
FIXTURE = "core/bench/deque-exact"
RESOLVER = "core/bench/slice-match/query-only/Worker.lean"


def source(args, stage):
    revision, issuer, previous, fixture = STAGES[stage]
    dest = args.cache / "sources" / stage
    if not (dest / "ready").exists():
        git_files(args.repo, revision, ["core/std"], dest)
        git_files(args.repo, fixture, [FIXTURE, "core/bench/owned-vector/scoped_ir.py",
                                       "core/bench/owned-vector/owner_trace.h"], dest)
        git_files(args.repo, issuer, [RESOLVER], dest)
        if previous:
            git_files(args.repo, previous, ["core/std"], dest / "prior")
        (dest / "ready").touch()
    return dest


def prepare(args, stage):
    src = source(args, stage)
    fixture = src / FIXTURE
    spec = importlib.util.spec_from_file_location("original_ring_meter", fixture / "perf.py")
    meter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(meter)
    directory = args.cache / "products" / stage
    manifest = directory / "products.json"
    if manifest.exists():
        return directory, meter, json.loads(manifest.read_text())
    core = value_compiler(args.repo, STAGES[stage][1], args.cache, args.lake, getattr(args, stage + "_core"))
    os.environ["LEAN_PATH"] = str(core / ".lake/build/lib/lean")
    os.environ["RUSTC"] = str(args.rustc)
    meter.cc = str(args.cc)
    rust = run([args.rustc, "--version"]).strip()
    if not rust.startswith("rustc 1.88.0 "):
        raise ValueError(("original VecDeque control requires Rust 1.88.0", rust))
    revision, issuer, previous, fixture_revision = STAGES[stage]
    bindings = {}
    for kind in ("word", "owner"):
        for role in meter.roles:
            if role == "previous" and not previous:
                continue
            sub = directory / kind / role
            sub.mkdir(parents=True, exist_ok=True)
            exact = role in ("checked", "rust") or (role == "previous" and stage == "sparse")
            policy = [] if exact else ["-DGEOMETRIC"]
            run([args.cc, *meter.flags, "-std=c11", *policy, "-c", fixture / "cost.c", "-o", sub / "main.o"])
            if role == "rust":
                obj = meter.compile_rust(sub, kind, False)
                libs = ["-ldl", "-lm", "-lpthread"]
                worker = "ring_work"
            else:
                library = (src / "prior" if role == "previous" else src) / "core/std/owned_deque.vive"
                _, worker = meter.compile_vive(core, library, sub, kind, "checked" if exact else "geometric")
                obj, libs = sub / "ordinary.o", []
            run([args.cc, sub / "main.o", obj, *libs, "-o", sub / "ordinary"])
            address, size = meter.position(sub / "ordinary")
            bindings[kind + "/" + role] = dict(worker=worker, address=address, text_bytes=size,
                                               policy="exact" if exact else "geometric")
    trace = directory / "refusal"
    trace.mkdir(exist_ok=True)
    checked = fixture / "trace.vive"
    run([core / ".lake/build/bin/vive", "check", checked])
    (trace / "unit.c").write_text(run([core / ".lake/build/bin/nativeC", "export", checked,
                                      "exact_trace", "vive_exact_trace"]))
    run([args.cc, "-O3", "-std=c11", "-I", core / "runtime", "-I", trace,
         fixture / "native.c", "-o", trace / "checked"])
    run([args.rustc, "--edition=2021", "-O", fixture / "stock.rs", "-o", trace / "rust"])
    record = dict(source=revision, issuer=issuer, previous=previous, caller=fixture_revision,
                  rust=rust, clang=run([args.cc, "--version"]).splitlines()[0], workers=bindings)
    manifest.write_text(json.dumps(record, indent=2) + "\n")
    return directory, meter, record
