"""Compare native shrinking-window loads with an independent model and the reference interpreter."""
import argparse
import ctypes
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = 2**64 - 1


def expected(n, side, last, variant):
    base, count, total = 0, n, 0
    while count > 1:
        half = count // 2
        mid = side if variant == "overwrite" else (base + half) & MAX
        if mid >= n:
            return None
        total += mid + 9
        if side == 0:
            base = mid
        count -= half
        if variant == "backedge":
            base = side
    return total + last + 9 if last < n else None


def check(compiler):
    word = ctypes.c_uint64
    template = (HERE / "walk.vive").read_text()
    variants = {
        "window": template,
        "overwrite": template.replace("  span.load value view mid",
                                      "  set mid side\n  span.load value view mid"),
        "backedge": template.replace("  jump head", "  set base side\n  jump head"),
    }
    observed = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for name, program in variants.items():
            source, native, lib = (tmp / (name + ext) for ext in (".vive", ".c", ".so"))
            source.write_text(program)
            native.write_bytes(subprocess.check_output([compiler, "export", source, "run", "vive_walk"]))
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-fPIC", "-shared",
                            "-I", CORE / "runtime", native, "-o", lib], check=True)
            run = ctypes.CDLL(str(lib)).vive_walk
            run.argtypes = [word, word, word, ctypes.POINTER(word)]
            run.restype = ctypes.c_bool
            for n in (0, 1, 2, 3, 6, 11, 17):
                for side, last in product((0, 1, n + 3, MAX), (0, n // 2, n, MAX)):
                    value = expected(n, side, last, name)
                    out = word(MAX)
                    status = run(n, side, last, ctypes.byref(out))
                    assert (status, out.value) == (value is not None, value if value is not None else MAX)
                    if n in (0, 6, 17):
                        raw = json.loads(subprocess.check_output([compiler, "reference", source, "run",
                                                                 *map(str, (n, side, last))]))
                        assert raw == ({"status": "ok", "result": value} if value is not None else {"status": "err", "result": None})
                    observed += 1
    print(f"{observed} native observations and 144 reference observations agree")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    check(p.parse_args().compiler.resolve())
