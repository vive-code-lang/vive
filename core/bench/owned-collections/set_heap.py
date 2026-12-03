"""Audit the exact release objects for live requested heap bytes and physical set keys."""
import argparse
from collections import Counter
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from oracle import digest

HERE = Path(__file__).resolve().parent


def check(bins, report, *, sizes=(4096, 65536), cc=None, cxx=None):
    cc = cc or os.getenv("CC", "clang")
    cxx = cxx or os.getenv("CXX", "clang++")
    pairs = [(lo, hi) for lo in range(2) for hi in range(4)]
    with TemporaryDirectory(prefix="vive-set-heap-") as tmp, report.open("w") as f:
        tmp = Path(tmp)
        write = csv.writer(f, delimiter="\t", lineterminator="\n").writerow
        write(["records", "reserved", "app", "digest", "allocations", "frees", "reallocations", "peak_requested_bytes",
               "total_requested_bytes", "physical_payloads", *(f"words_{lo}_{hi}" for lo, hi in pairs)])
        flags = ["-std=c11", "-O3", "-march=x86-64-v3"]
        subprocess.run([cc, *flags, "-c", HERE/"set_heap.c", "-o", tmp/"heap.o"], check=True)
        for app, obj in [("cpp", "cpp.o"), ("rust", "librust.a"), ("vive", "set.o")]:
            symbol = "vive_owned_set" if app == "vive" else "run_set"
            subprocess.run([cc, *flags, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", "-c",
                            HERE.parent/"owned-vector/driver.c", "-o", tmp/"driver.o"], check=True)
            subprocess.run([cxx if app == "cpp" else cc, tmp/"driver.o", tmp/"heap.o", bins/obj,
                            "-pthread", "-lm", "-ldl", "-o", tmp/"set"], check=True)
            for n in sizes:
                # Initial inserts, independent duplicates, probes including the miss, then takes.
                counts = Counter((i & 1, (i >> 1) & 3) for visit in
                                 [range(n), range(0, n, 2), range(n + 1), range(0, n, 2)] for i in visit)
                expected = digest("set", n)
                for reserve in (0, 1):
                    p = subprocess.run([tmp/"set", str(n), str(reserve), "1"], capture_output=True,
                                       text=True, check=True)
                    assert int(p.stdout.split()[0]) == expected
                    alloc, frees, resizes, peak, total, *values = map(int, p.stderr.split())
                    assert alloc == frees and values == [counts[pair] for pair in pairs]
                    write([n, reserve, app, expected, alloc, frees, resizes, peak, total, sum(values), *values])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    check(args.bin_dir.resolve(), args.out)
