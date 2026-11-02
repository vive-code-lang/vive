"""Outer phase recorder: actual process metadata and regular-file streams."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from journal import run, utc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command and args.command[0] == "--" else args.command
    if not command:
        parser.error("supply a command after --")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    receipt = dict(argv=sys.argv, cwd=str(Path.cwd()), launcher_pid=os.getpid(),
                   start_utc=utc(), monotonic_start_ns=time.monotonic_ns(),
                   selected_environment={k: os.environ[k] for k in
                                         ("CC", "CXX", "RUSTC", "PYTHONPATH", "ASAN_OPTIONS", "UBSAN_OPTIONS") if k in os.environ})
    code = 1
    child_exit = None
    try:
        # Longer than a nested command's five-second cancellation bound.
        child_exit = run(out / "commands.jsonl", command, stop_timeout=15).returncode
        code = child_exit
    except subprocess.CalledProcessError as error:
        child_exit = error.returncode
        code = child_exit if child_exit >= 0 else 128 - child_exit
    except BaseException as error:
        code = 130 if isinstance(error, KeyboardInterrupt) else 127 if isinstance(error, OSError) else 1
        receipt["exception"] = dict(type=type(error).__name__, message=str(error))
    finally:
        receipt.update(exit=code, child_exit=child_exit, status="success" if code == 0 else "failed",
                       end_utc=utc(), monotonic_end_ns=time.monotonic_ns(),
                       child_metadata="commands.jsonl", streams="streams/")
        (out / "outer.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(out / "outer.json")
    raise SystemExit(code)


if __name__ == "__main__":
    main()
