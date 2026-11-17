"""Compare registered packet, drain, error, cleanup and log callbacks against pinned FFmpeg."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(args, mode):
    build = getattr(args, mode).resolve()
    client = args.out / (mode + "-vvenc-abi")
    with (args.out / (mode + "-build.log")).open("wb") as log:
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk",
                        "VVENC_CLIENT=" + str(client), client], cwd=build,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    result = subprocess.run([client], capture_output=True)
    (args.out / (mode + ".stdout")).write_bytes(result.stdout)
    (args.out / (mode + ".stderr")).write_bytes(result.stderr)
    result.check_returncode()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor() as workers:
        stock, candidate = workers.map(lambda mode: run(args, mode), ("stock", "candidate"))
    for name in ("stdout", "stderr"):
        original = getattr(stock, name).splitlines(keepends=True)
        checked = getattr(candidate, name).splitlines(keepends=True)
        for n, (a, b) in enumerate(zip_longest(original, checked)):
            if a != b:
                raise ValueError(f"{name} line {n + 1}: stock {a!r}, candidate {b!r}")
    lines = stock.stdout.decode().splitlines()
    _, *values = lines[-1].split()
    counts = {k: int(v) for k, v in (item.split("=") for item in values)}
    result = {"stock_exit": stock.returncode, "candidate_exit": candidate.returncode,
              "cases": counts, "borrowed_planes_checked": 3 * sum(line.startswith("submit pts=") for line in lines),
              "trace_lines": len(lines), "matched_stderr_lines": len(stock.stderr.splitlines())}
    (args.out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)


if __name__ == "__main__":
    main()
