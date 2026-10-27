"""Check ordering partitions, projected search, and settlement of the original owners."""
import argparse
from bisect import bisect_left, bisect_right
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / ".lake/build/bin/nativeC"
SOURCE = HERE / "records.vive"


def cases():
    for n, mask, op in product((0, 1, 3, 9, 16, 17, 23), (0, 3, 15, 31), range(3)):
        targets = {0} if op == 0 else {0, 1, 2, 4, n // 2, max(n-1, 0), n, n+1, 2**64-1}
        for k, denied in product(sorted(targets), range(-1, n+3)):
            yield n, mask, op, k, denied


def verify(args, raw):
    n, mask, op, k, deny = args
    ok, result, attempts, *tokens = raw.split()
    ok, result, attempts = map(int, (ok, result, attempts))
    events = [tuple(map(int, token.split(","))) for token in tokens]
    backing = int(n > 0)
    if n and deny == 0:
        assert (ok, result, attempts, events) == (0, 0, 1, [])
        return ok, result

    count = deny-backing if backing <= deny < backing+n else n
    calls = backing + count + int(count < n or op == 2)
    assert ok and calls == attempts
    rank = lambda i: (7*i+3) & mask
    ids = list(range(count))
    ranks = sorted(map(rank, ids))
    if count < n:
        expected = 3
    elif op == 2:
        if deny == backing+n:
            expected = 3
        else:
            assert events.pop(0) == (backing+n, 16, 99)
            lo, hi = bisect_left(ranks, k), bisect_right(ranks, k)
            expected = ((lo*257+hi)*257+lo)*2+int(lo!=hi)
    else:
        expected = 2 if op == 1 and k >= n else 1
    assert result == expected, (args, raw)

    order = [i for _, _, i in reversed(events)]
    assert sorted(order) == ids
    assert all((attempt, size) == (backing+i, 16) for attempt, size, i in events)
    priorities = list(map(rank, order))
    if count < n or (op == 1 and k >= n):
        assert order == ids
    elif op == 1:
        assert priorities[k] == ranks[k]
        assert all(r <= ranks[k] for r in priorities[:k])
        assert all(r >= ranks[k] for r in priorities[k+1:])
    else:
        assert priorities == ranks
    return ok, result


def main(sanitize):
    rows = list(cases())
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        (tmp / "unit.c").write_bytes(subprocess.check_output([NATIVE, "export", SOURCE, "priority_ops", "vive_probe"]))
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"] if sanitize else []
        exe = tmp / "run"
        subprocess.run([os.getenv("CC", "cc"), "-O2", *flags, "-I", CORE/"runtime", "-I", tmp,
                        CORE/"bench/deque-gap/audit.c", "-o", exe], check=True)
        data = "".join(" ".join(map(str, row))+"\n" for row in rows)
        output = subprocess.check_output([exe], input=data, text=True).splitlines()
        refs = 0
        for i, (row, raw) in enumerate(zip(rows, output, strict=True)):
            ok, result = verify(row, raw)
            if i % max(1, len(rows)//51) == 0:
                *args, denied = row
                opts = ["--deny-allocation", str(denied)] if denied >= 0 else []
                value = json.loads(subprocess.check_output([NATIVE, "reference", SOURCE, "priority_ops",
                                                            *map(str, args), *opts]))
                assert value == dict(status="ok" if ok else "err", result=result if ok else None)
                refs += 1
    print(f"{len(rows)} priority sort/selection/search and ownership histories, {refs} reference outcomes passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    main(parser.parse_args().sanitize)
