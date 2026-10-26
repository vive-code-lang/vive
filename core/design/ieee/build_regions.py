"""Build the scalar region evaluator against an existing Vive Core Lean build."""
import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def build(lean, core_lib, work):
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]),
               LEAN_PATH=os.pathsep.join(map(str, (work, core_lib))))
    for name in ("Reference", "Proofs", "Scalar", "Outcomes", "Source", "Native"):
        subprocess.run([lean, "-o", work / (name + ".olean"), name + ".lean"],
                       cwd=HERE, env=env, check=True)
    return env


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", required=True, type=Path)
    cli.add_argument("--core-lib", required=True, type=Path)
    cli.add_argument("--work", required=True, type=Path)
    cli.add_argument("mode", choices=("check", "run", "emit"))
    cli.add_argument("sources", nargs="+", type=Path)
    args = cli.parse_args()
    lean, lib, work = (p.resolve() for p in (args.lean, args.core_lib, args.work))
    sources = [p.resolve() for p in args.sources]
    env = build(lean, lib, work)
    raise SystemExit(subprocess.run([lean, "--run", "Region.lean", args.mode, *sources],
                                    cwd=HERE, env=env).returncode)
