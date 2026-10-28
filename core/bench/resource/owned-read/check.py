"""Replay the checked read protocol, its native histories, and its Lean witnesses."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

def run(out):
    os.environ["VIVE_OWNED_READ_RESULTS"] = str(out.resolve())
    import replay
    import exclusions
    import countermodels
    import histories
    replay.main()
    exclusions.main()
    countermodels.main()
    histories.main()
    proof = subprocess.run(["lake","env","lean",replay.HERE/"Source.lean"], cwd=replay.CORE,
                           check=True, capture_output=True, text=True)
    (out/"proof.log").write_text(proof.stdout+proof.stderr)
    print(proof.stdout, end="")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="keep raw rows and native products in this directory")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        run(args.out)
    else:
        with tempfile.TemporaryDirectory(prefix="vive-owned-read-") as tmp:
            run(Path(tmp))
