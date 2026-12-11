"""Replay the checked read protocol, its native histories, and its Lean witnesses."""
import argparse
import os
from pathlib import Path
import tempfile


def run(out, proof_only):
    out = out.resolve()
    os.environ["VIVE_OWNED_READ_RESULTS"] = str(out)
    import replay

    if not proof_only:
        import exclusions
        import countermodels
        import histories

        replay.main()
        exclusions.main()
        countermodels.main()
        histories.main()

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(out), env.get("LEAN_PATH"))))
    lean = ["lake", "-d", replay.CORE, "env", "lean", f"--root={replay.HERE}"]
    with (out / "proof.log").open("w") as log:
        for name in ("Source", "ReceiptCallers"):
            proof = replay.run([*lean, "-o", out / f"{name}.olean", replay.HERE / f"{name}.lean"], env=env)
            log.write(proof)
            print(proof, end="")
    receipts = replay.run([*lean, "--run", replay.HERE / "ReceiptWitness.lean"], env=env)
    (out / "receipts.tsv").write_text(receipts)
    print("Receipt witnesses passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="keep raw rows and native products in this directory")
    parser.add_argument("--proof-only", action="store_true", help="run the Lean proofs and receipt witnesses")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        run(args.out, args.proof_only)
    else:
        with tempfile.TemporaryDirectory(prefix="vive-owned-read-") as tmp:
            run(Path(tmp), args.proof_only)
