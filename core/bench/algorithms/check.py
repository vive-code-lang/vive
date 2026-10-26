"""Check sorted subspan results and refusal of a live heap's replacement backing."""
import argparse
from bisect import bisect_left, bisect_right
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = 2**64 - 1


def output(*cmd):
    return subprocess.check_output(cmd, text=True)


def main(bins, sanitize):
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        unit = tmp/"search.c"
        unit.write_text(output(bins/"nativeC", "export", HERE/"search.vive", "search_slice", "vive_search"))
        lib = tmp/"search.so"
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-shared", "-I", CORE/"runtime", unit, "-o", lib], check=True)
        search = ctypes.CDLL(str(lib)).vive_search
        word = ctypes.c_uint64
        search.argtypes = [word] * 4 + [ctypes.POINTER(word)]
        search.restype = ctypes.c_bool
        data = [0, 3, 3, 3, 8, MAX]
        total = 0
        for start in range(len(data) + 1):
            for count in range(len(data) - start + 1):
                span = data[start:start + count]
                for key in (0, 1, 3, 7, 8, MAX):
                    lo, hi = bisect_left(span, key), bisect_right(span, key)
                    for op, expected in enumerate((lo, hi, 2 * lo + (lo < hi))):
                        dst = word(MAX)
                        assert search(start, count, key, op, ctypes.byref(dst)) and dst.value == expected
                        if start == 1 and count in (0, 3):
                            ref = json.loads(output(bins/"nativeC", "reference", HERE/"search.vive", "search_slice",
                                                    *map(str, (start, count, key, op))))
                            assert ref == dict(status="ok", result=expected)
                        total += 1
        for start, count in [(MAX, 1), (len(data), 1), (1, MAX)]:
            dst = word(MAX)
            assert not search(start, count, 3, 0, ctypes.byref(dst)) and dst.value == MAX
        print(f"{total} subspan searches match bisect; out-of-range spans preserve the output")

        source = HERE/"heap_refusal.vive"
        (tmp/"retry.c").write_text(output(bins/"nativeC", "export", source, "retry", "vive_retry"))
        flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
        exe = tmp/"retry"
        subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", CORE/"runtime", "-I", tmp,
                        HERE/"heap_refusal.c", "-o", exe], check=True)
        for deny in (False, True):
            flags = ["--deny-allocation", "3"] if deny else []
            ref = json.loads(output(bins/"nativeC", "reference", source, "retry", *flags))
            assert ref == dict(status="ok", result=int(deny)), ref
            subprocess.run([exe, "2" if deny else "0"], check=True)
        print("Heap growth and retry preserve both payloads, pop order and exact frees")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin-dir", type=Path, default=CORE/".lake/build/bin")
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    main(args.bin_dir.resolve(), args.sanitize)
