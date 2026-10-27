"""Check comparison by selected fields while both explicit-settlement payloads remain live."""
import argparse
from importlib import import_module
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE))
probe = import_module("bench.deque-gap.check")


def expected(x, y, z, w, denied):
    left, right = (x, z), (y, w)
    order = 0 if left < right else 2 if left > right else 1
    return True, ((order * 33 + z) * 33 + w + 1) & probe.MASK, 0, []


def rejects(tmp):
    prelude = ("import storage\nresource Pending id:word\n"
               "record Job<V> value:V order rank:word\n")
    pair = "a:ref<Job<Pending>> b:ref<Job<Pending>> out?:word"
    source = {
        "hash": ("a:ref<Job<Pending>> out?:word", "ref.hash out a", "key bound"),
        "equal": (pair, "ref.eq out a b", "key bound"),
        "owned": ("a:Job<Pending> b:Job<Pending> out?:word", "value.cmp out a b", "key bound"),
    }
    programs = [(name, f"proc bad in {args} ok = out err =\n  {op}\n  return ok\nend", reason)
                for name, (args, op, reason) in source.items()]
    programs += [
        ("drop", "proc bad in a:Job<Pending> ok - err -\n  drop a\n  return ok\nend", "no implicit disposer"),
        ("bad_rank", "record Other<V> order value:V rank:word\n"
         "proc bad in a:ref<Other<Pending>> b:ref<Other<Pending>> out?:word ok = out err =\n"
         "  ref.cmp out a b\n  return ok\nend", "order bound"),
        ("private", "proc bad in a:ref<Opaque> out?:ref<word>@a ok = out err =\n"
         "  ref.field out a rank\n  return ok\nend", "private to its module"),
    ]
    (tmp / "opaque.vive").write_text("import storage\nprivate record Opaque order rank:word value:word\n")
    for name, code, reason in programs:
        path = tmp / (name + ".vive")
        path.write_text("import opaque.vive\n" + prelude + code + "\n")
        result = subprocess.run([probe.BINS / "vive", "check", path], text=True, capture_output=True)
        assert result.returncode and reason in result.stderr, (name, result.stderr)
    return len(programs)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sanitize", action="store_true")
    args = p.parse_args()
    vals = (0, 1, 2, 17, (1 << 64) - 1)
    cases = ((*fields, -1) for fields in product(vals, repeat=4))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        refusals = rejects(tmp)
        count, refs = probe.check(HERE / "priority.vive", "projected", cases, expected, args.sanitize, tmp)
    print(f"{count} nested-priority cases, {refs} reference cases and {refusals} static refusals passed")
