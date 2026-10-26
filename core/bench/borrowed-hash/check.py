"""Compare borrowed structural hashes and original owner lifetimes with independent oracles."""
import argparse
from importlib import import_module
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
sys.path.insert(0, str(CORE))
digest = import_module("bench.derived-keys.check").digest
MASK = (1 << 64) - 1


def expected(n, salt):
    lane = salt ^ 231
    words = [((i * 17) + salt) & MASK for i in range(n)]
    inner = [lane, n, *words]
    whole = [salt & 7, *inner, n ^ 90]
    values = (digest(whole), digest(inner), digest([n, *words]), digest([lane]))
    h = 0
    for value in values:
        h = (33 * h + value) & MASK
    return h


def build(tmp, source, proc, sanitize):
    unit = tmp / "unit.c"
    unit.write_bytes(subprocess.check_output([BIN / "nativeC", "export", source, proc, "vive_probe"]))
    exe = tmp / "probe"
    flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer"] if sanitize else []
    subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime",
                    "-I", tmp, HERE / "audit.c", "-o", exe], check=True)
    return exe


def check(sanitize):
    source = HERE / "probe.vive"
    cases = list(product((0, 1, 2, 3, 7, 16, 31, 65, 129), (0, 1, 90, 231, 2**63, MASK), (-1, 0, 1)))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        exe = build(tmp, source, "hash_views", sanitize)
        data = "".join(f"{n} {salt} {deny}\n" for n, salt, deny in cases)
        rows = subprocess.check_output([exe], input=data, text=True).splitlines()
        refs = 0
        for i, ((n, salt, deny), row) in enumerate(zip(cases, rows, strict=True)):
            ok = not (n and deny == 0)
            h = expected(n, salt) if ok else 0
            assert tuple(map(int, row.split())) == (int(ok), h, int(n != 0)), (n, salt, deny, row)
            if i % 7 == 0:
                opts = ["--deny-allocation", str(deny)] if deny >= 0 else []
                ref = json.loads(subprocess.check_output([BIN / "nativeC", "reference", source,
                                                          "hash_views", str(n), str(salt), *opts]))
                assert ref == {"status": "ok" if ok else "err", "result": h if ok else None}, (n, salt, deny, ref)
                refs += 1
        bad = tmp / "unbounded.vive"
        bad.write_text("import storage\nproc bad<T> in key:ref<T> result?:word ok key result err key\n"
                       "  ref.hash result key\n  return ok\nend\n")
        rejected = subprocess.run([BIN / "vive", "check", bad], capture_output=True, text=True)
        assert rejected.returncode and "does not satisfy the key bound" in rejected.stderr + rejected.stdout
    print(f"{len(cases)} nested hash, live-loan and allocation histories, {refs} reference checks, "
          "and the unconstrained key rejection passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    check(parser.parse_args().sanitize)
