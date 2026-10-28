"""Compare borrowed owners at equal prefixes, unsigned boundaries and exhaustion."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3]
BIN = CORE / ".lake/build/bin"
MASK = 2**64 - 1


def cases():
    words = (0, 1, 2**63 - 1, 2**63, MASK)
    pairs = set()
    for nl, nr, a, b in product(range(3), range(3), words, words):
        for la, ra, lb, rb in ((a, b, MASK, 0), (0, 0, a, b), (a, b, 0, 0), (a, a, b, b)):
            pairs.add((nl, nr, la, ra, lb, rb))
    return sorted(pairs)


def expected(row):
    nl, nr, la, ra, lb, rb = row
    a, b = (la, lb)[:nl], (ra, rb)[:nr]
    return 1 + (a > b) - (a < b)


def check(tmp, sanitize):
    src = HERE / "probe.vive"
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", src, "borrowed_order", "vive_order"]))
    (tmp / "driver.c").write_text('''#include <stdio.h>
#include <inttypes.h>
#include "unit.c"
int main(void) {
    uint64_t n, m, a, b, c, d, r;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
                 &n, &m, &a, &b, &c, &d) == 6) {
        if (!vive_order(n, m, a, b, c, d, &r)) return 1;
        printf("%" PRIu64 "\\n", r);
    }
}''')
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    sp.run([os.getenv("CC", "cc"), "-O2", "-std=c11", *flags, "-I", CORE / "runtime",
            tmp / "driver.c", "-o", tmp / "probe"], check=True)
    rows = cases()
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    native = list(map(int, sp.check_output([tmp / "probe"], input=data, text=True).splitlines()))
    assert native == [expected(row) for row in rows]
    reference = rows[::31]
    for row in reference:
        answer = json.loads(sp.check_output([BIN / "nativeC", "reference", src, "borrowed_order", *map(str, row)]))
        assert answer == dict(status="ok", result=expected(row))
    print(len(rows), "borrowed-order native comparisons;", len(reference), "Reference")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), parser.parse_args().sanitize)
