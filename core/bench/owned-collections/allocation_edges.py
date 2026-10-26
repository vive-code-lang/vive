"""Compare checked allocator refusal with actual libc interposition at -O0/-O3."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE / "allocation_edges.vive"


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def check(bins, cc):
    with tempfile.TemporaryDirectory(prefix="vive-allocation-edges-") as temp:
        tmp = Path(temp)
        unit = tmp / "edges.c"
        unit.write_text(output(bins / "nativeC", "export", SOURCE, "allocation_edges", "vive_allocation_edges"))
        cases = []
        for x in ("7", "18446744073709551615"):
            for denied in range(7):  # Zero lets all six real allocations succeed.
                refusal = ["--deny-allocation", str(denied - 1)] if denied else []
                ref = json.loads(output(bins / "vive", "run", SOURCE, "allocation_edges", x, *refusal))
                assert ref["status"] == "ok" and (not denied or ref["result"] == denied), ref
                cases.append((x, denied, ref["result"]))
        for opt in ("-O0", "-O3"):
            exe = tmp / "edges"
            subprocess.run([cc, "-std=c11", opt, "-I", CORE / "runtime", unit, HERE / "allocation_edges.c",
                            "-o", exe], check=True)
            for x, denied, expected in cases:
                ok, result, calls, releases, key_dropped = output(exe, str(denied), x).split()
                # realloc(NULL, n) may compile to malloc(n). A nonempty resize
                # must still act on its old pointer and preserve it on failure.
                kinds = ("m", "c", "nm", "r", "nm", "m")
                assert len(calls) == (denied or 6) and all(c in k for c, k in zip(calls, kinds)), (opt, denied, calls)
                successful = calls[:-1] if denied else calls
                assert ok == "1" and int(result) == expected, (opt, denied, result, expected)
                assert int(releases) == len(successful) - successful.count("r"), (opt, denied, releases)
                assert int(key_dropped) == int(not denied), (opt, denied, key_dropped)
            print(f"{cc} {opt}: actual allocator calls, six refusal edges, payload and releases match the reference")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    check(args.bin_dir.resolve(), args.cc)
