"""Check physical ownership and order after indexed edits on pending resources."""
import argparse
import ctypes
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MAX = 2**64 - 1


def model(op, i, j, k):
    seq = list(range(5))
    frees = []
    if op == 0:
        ok = i < len(seq)
        item = 77
        if ok:
            item, seq[i] = seq[i], item
        frees.append(item)
    elif op == 1:
        ok = max(i, j) < len(seq)
        if ok:
            seq[i], seq[j] = seq[j], seq[i]
    elif op == 2:
        ok = i <= j <= len(seq)
        if ok:
            seq[i:j] = reversed(seq[i:j])
    else:
        ok = i <= j <= k <= len(seq)
        if ok:
            seq[i:k] = seq[j:k] + seq[i:j]
    frees.extend(reversed(seq))
    digest = int(ok)
    for value in frees:
        digest = (digest * 131 + value) & MAX
    return digest, frees


def check(bins, tmp, sanitize):
    cc = os.environ.get("CC", "clang")
    source = HERE/"indexed.vive"
    native = bins/"nativeC"
    def export(entry, symbol, target):
        target.write_bytes(subprocess.check_output([native, "export", source, entry, symbol]))
    def reference(entry, args, extra=()):
        return json.loads(subprocess.check_output([native, "reference", source, entry, *map(str, args), *extra]))

    export("edit", "vive_edit", tmp/"unit.c")
    export("alias", "vive_alias", tmp/"alias.c")
    export("choose", "vive_choose", tmp/"choose.c")
    flags = [cc, "-std=c11", "-O2", "-I", CORE/"runtime", "-I", tmp]
    subprocess.run([*flags, "-fPIC", "-shared", HERE/"indexed_audit.c", tmp/"alias.c", tmp/"choose.c", "-o", tmp/"index.so"], check=True)
    lib = ctypes.CDLL(str(tmp/"index.so"))
    word = ctypes.c_uint64
    ptr = ctypes.POINTER(word)
    lib.edit_trace.argtypes = [word]*4 + [ctypes.c_size_t, ptr, ptr]
    lib.edit_trace.restype = ctypes.c_bool
    lib.vive_alias.argtypes = [word, ptr]
    lib.vive_alias.restype = ctypes.c_bool
    lib.vive_choose.argtypes = [word]*3 + [ptr]
    lib.vive_choose.restype = ctypes.c_bool
    domain = (*range(7), MAX)
    count = 0
    for op, dims in enumerate((1, 2, 2, 3)):
        for indices in itertools.product(domain, repeat=dims):
            args = (op, *indices, *([0] * (3 - dims)))
            expected, frees = model(*args)
            result = word(MAX)
            order = (word*6)(*[MAX]*6)
            assert lib.edit_trace(*args, MAX, ctypes.byref(result), order)
            assert result.value == expected and list(order) == frees + [MAX] * (6-len(frees)), args
            if all(i in (0, 3, 6) for i in indices):
                assert reference("edit", args) == {"status": "ok", "result": expected}
            count += 1
    for attempt in range(7):
        result = word(MAX)
        order = (word*6)(*[MAX]*6)
        assert not lib.edit_trace(0, 2, 0, 0, attempt, ctypes.byref(result), order)
        frees = list(reversed(range(max(0, attempt-1))))
        assert result.value == MAX and list(order) == frees + [MAX] * (6-len(frees))
        assert reference("edit", [0, 2, 0, 0], ["--deny-allocation", str(attempt)]) == {"status": "err", "result": None}
    for i, expected in ((0, 137), (1, 145), (2, None), (MAX, None)):
        result = word(MAX)
        assert lib.vive_alias(i, ctypes.byref(result)) == (expected is not None)
        assert result.value == (MAX if expected is None else expected)
        assert reference("alias", [i])["result"] == expected
    for op, a, b in itertools.product(range(3), (0, 1, 2**63, MAX), (0, 1, 2**63, MAX)):
        expected = (11 if a == b else a, max(a, b), 13 if a <= b else a)[op]
        result = word(MAX)
        assert lib.vive_choose(op, a, b, ctypes.byref(result)) and result.value == expected
        assert reference("choose", [op, a, b])["result"] == expected
    if sanitize:
        exe = tmp/"sanitize"
        subprocess.run([*flags, "-DINDEXED_STANDALONE", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                        HERE/"indexed_audit.c", "-o", exe], check=True)
        subprocess.run([exe], check=True)
    print(f"{count} indexed traces agree on results and physical release order; seven allocation refusals, four aliased-index and 48 select cases pass")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE/".lake/build/bin")
    parser.add_argument("--sanitize", action="store_true")
    opt = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(opt.bin_dir.resolve(), Path(tmp), opt.sanitize)
