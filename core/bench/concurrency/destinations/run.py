"""Compare two task_group implementations with the same compiler, runtime and jobs."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
WORD = ctypes.c_uint64


def build(work, tasks):
    work.mkdir()
    (work / "tasks.vive").write_text(tasks.read_text())
    (work / "sync.vive").write_text((CORE / "std/sync.vive").read_text())
    source = work / "group.vive"
    source.write_text((HERE / source.name).read_text().replace("../../../std/tasks.vive", "tasks.vive"))
    with (work / "group.c").open("w") as out:
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export", source, "group", "vive_group",
                        "--trust-foreign-module", work / "sync.vive"], stdout=out, check=True)
    binary = work / "group.so"
    subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O3", "-fPIC", "-shared", "-pthread",
                    "-I", CORE / "runtime", CORE / "runtime/sync.c", work / "group.c", "-o", binary], check=True)
    function = ctypes.CDLL(str(binary)).vive_group
    function.argtypes = [WORD, WORD, WORD, ctypes.POINTER(WORD)]
    function.restype = ctypes.c_bool
    return function


def expected(n, rounds):
    mask = (1 << 64) - 1
    total = 0
    for i in range(1, n + 1):
        x = i
        for _ in range(rounds):
            x = ((x ^ (x >> 19)) * 0x9e3779b97f4a7c15) & mask
        total += x * i
    return total & mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", required=True, type=Path, help="earlier tasks.vive source")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=4096)
    parser.add_argument("--rounds", type=int, nargs="+", default=[0, 1024])
    parser.add_argument("--workers", type=int, nargs="+", default=[1, 4])
    parser.add_argument("--pairs", type=int, default=40)
    args = parser.parse_args()
    data = dict(host=platform.platform(), jobs=args.jobs, rows=[])
    with TemporaryDirectory() as tmp:
        functions = {arm: build(Path(tmp) / arm, src) for arm, src in
                     (("before", args.before), ("after", CORE / "std/tasks.vive"))}
        for rounds in args.rounds:
            target = expected(args.jobs, rounds)
            for workers in args.workers:
                row = dict(rounds=rounds, workers=workers, checksum=target, before=[], after=[])
                result = WORD()
                for pair in range(-1, args.pairs):
                    for arm in functions if pair % 2 == 0 else reversed(functions):
                        start = perf_counter_ns()
                        ok = functions[arm](args.jobs, workers, rounds, ctypes.byref(result))
                        elapsed = perf_counter_ns() - start
                        if not ok or result.value != target:
                            raise ValueError((arm, rounds, workers, ok, result.value, target))
                        if pair >= 0:
                            row[arm].append(elapsed)
                row["median_ns"] = {arm: median(row[arm]) for arm in functions}
                data["rows"].append(row)
                print(rounds, workers, row["median_ns"])
    args.out.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
