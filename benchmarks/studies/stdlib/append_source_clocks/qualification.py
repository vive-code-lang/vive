"""Run the original append ownership and scalar-bit conformance programs."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import archive, issuer_lock, sequence, source


def check_sources(args, spec):
    versions = [("historical", spec["subject"], spec["issuer"])]
    if args.full and args.family == "ordered":
        versions.append(("preserving", spec["preserving_source"], spec["preserving_issuer"]))
    supplied = json.loads(args.issuers.read_text()) if args.issuers else {}
    args.source_checks.mkdir(parents=True, exist_ok=True)
    result = {}
    for role, pin, revision in versions:
        sdk = sequence.compiler(args.repo, args.cache / "issuers", {"issuer": revision},
                                Path(supplied[revision]["core"]) if revision in supplied else None)
        core = source(args.repo, args.cache, args.family, pin, revision)
        inputs = (["core/bench/owned-vector/owner_trace.h"] if args.family == "ordered" else
                  ["core/spec/examples/storage-scalar-extend.vive", "core/spec/examples/storage-extend-owner.vive"])
        with issuer_lock(core.parent / "qualification"):
            missing = [name for name in inputs if not (core.parent / name).is_file()]
            if missing:
                archive(args.repo, pin, missing, core.parent)
        script = core / ("bench/btree-order/check_append.py" if args.family == "ordered" else "bench/scalar-extend/check.py")
        target = args.source_checks / role
        env = {**os.environ, "CC": os.environ.get("CC", "clang-18"),
               "RUSTC": os.environ.get("RUSTC") or subprocess.check_output(
                   ["rustup", "which", "--toolchain", "1.88.0", "rustc"], text=True).strip(),
               "LEAN_PATH": str(sdk / ".lake/build/lib/lean")}
        subprocess.run([sys.executable, "-I", "-S", "-B", __file__, script, core, pin, sdk,
                        revision, target, args.repo], env=env, check=True, stdout=sys.stderr)
        result[role] = {"source": pin, "issuer": revision, "operator": str(script.relative_to(core.parent)),
                        "observations": json.loads((target / "qualification.json").read_text())}
    return result


if __name__ == "__main__":
    script, core, pin, sdk, revision, target, repo = sys.argv[1:]
    sys.path.insert(0, str(Path(script).parent))
    sys.argv = [script, sdk, target]
    pins = {core: pin, sdk: revision}
    run = subprocess.run

    def original_run(command, *args, **kwargs):
        if command[:2] == ["git", "-C"] and command[3:] == ["rev-parse", "HEAD"]:
            revision = pins[str(command[2])]
            command = ["git", "-C", repo, "rev-parse", "--verify", revision + "^{commit}"]
        return run(command, *args, **kwargs)

    # Resolve the original provenance queries in the Git store used to restore these snapshots.
    with patch.object(subprocess, "run", original_run):
        runpy.run_path(script, run_name="__main__")
