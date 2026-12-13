"""Exercise the closed-but-held cursor library against a synchronous provider."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
REFUSALS = {
    "commit_open": ("live:LiveCursor receipt?:word ok receipt err live", "", "call commit_txn live receipt ?", "expected Transaction, found LiveCursor"),
    "commit_held": ("held:HeldCursor receipt?:word ok receipt err held", "", "call commit_txn held receipt ?", "expected Transaction, found HeldCursor"),
    "drop_held": ("held:HeldCursor ok - err held", "", "drop held", "no implicit disposer"),
    "extract_transaction": ("held:HeldCursor ok held err held", "locals txn:Transaction h:word", "unpack held txn h\n  pack held txn h", "private to its module"),
    "use_moved_transaction": ("txn:Transaction receipt?:word ok receipt err txn", "locals live:LiveCursor", "call open_cursor txn live ?\n  call commit_txn txn receipt ?", "'txn' is not definitely live"),
}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--core", type=Path, default=CORE, help="Core checkout containing built vive and nativeC")
    args = parser.parse_args()
    tools = args.core.resolve() / ".lake/build/bin"
    subprocess.run([tools / "vive", "check", HERE / "client.vive"], check=True)
    with tempfile.TemporaryDirectory(prefix="vive-held-cursor-") as tmp:
        out = Path(tmp)
        (out / "cursor.vive").write_bytes((HERE / "cursor.vive").read_bytes())
        for name, (signature, locals_, body, error) in REFUSALS.items():
            source = out / f"{name}.vive"
            source.write_text('import "cursor.vive" (HeldCursor, LiveCursor, Transaction, commit_txn, open_cursor)\n'
                              f'proc misuse in {signature}\n  {locals_}\n  {body}\n  return ok\nend\n')
            result = subprocess.run([tools / "vive", "check", source], text=True, capture_output=True)
            if result.returncode != 1 or error not in result.stderr:
                raise RuntimeError(f"{name}: expected {error}\n{result.stderr}")
        print(f"{len(REFUSALS)} cursor misuses rejected", flush=True)
        with (out / "client.c").open("w") as c:
            subprocess.run([tools / "nativeC", "export", HERE / "client.vive", "run_case", "vive_run_case",
                            "--trust-foreign-module", HERE / "cursor.vive"], stdout=c, check=True)
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", *shlex.split(os.environ.get("CFLAGS", "-O2")),
                        "-I", args.core / "runtime", out / "client.c", HERE / "observer.c", "-o", out / "client"], check=True)
        subprocess.run([out / "client"], check=True)

if __name__ == "__main__":
    main()
