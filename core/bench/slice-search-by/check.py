"""Check each Rust comparison against its original Vive resident and final insertion position."""
import argparse
from bisect import bisect_left, bisect_right
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE / ".lake/build/bin"
SRC = HERE / "workload.vive"
MAX = (1 << 64) - 1


def checks():
    for n in (*range(20), 31, 32, 33, 63, 64, 65, 257):
        keys = sorted({0, 1, 2, 3, n // 4, n // 2, n, MAX, *(range(n // 2 + 3) if n < 20 else ())})
        calls = 0 if n == 0 else (n - 1).bit_length() + 1
        for mode in range(6):
            for key in keys:
                for ordinal in range(calls + 1):
                    yield n, key, mode, ordinal


def verify(row, value):
    n, key, mode, ordinal = row
    position, found = divmod(value >> 32, 2)
    token = value & 0xffffffff
    calls = 0 if n == 0 else (n - 1).bit_length() + 1
    assert position <= n and (not found or position < n)
    if mode != 5:
        keys = [(i // 4) * (1 if mode == 2 else 2) for i in range(n)]
        left, right = bisect_left(keys, key), bisect_right(keys, key)
        if mode == 3 or left == right:
            assert (position, found) == (left, 0)
        else:
            assert found and left <= position < right
    if ordinal == calls:
        assert token == 0
    else:
        assert token > 0
        index, order = divmod(token - 1, 4)
        assert index < n and order < 3
        actual = (index // 4) * (1 if mode == 2 else 2)
        expected = (0 if actual < key else 2 if actual > key or mode == 3 else 1)
        if mode == 5:
            expected = 2 if ordinal % 2 == 0 else 0
        assert order == expected


def negatives(tmp):
    cases = {
        "crossed": ("different view", """pub proc bad(a:slice<word>, b:slice<word>, p:SearchProbe<word>@a, order:word) ok = err =
  locals s:SliceSearch<word>@b
  call slice_search_answer<word> b p order s -> invalid invalid"""),
        "crossed-key": ("different view", """pub proc bad(a:slice<word>, b:slice<word>, p:SearchProbe<word>@a, k:ref<word>, t:ref<word>) ok = err =
  locals s:SliceSearch<word>@b
  call slice_search_key_answer<word,word> b p k t s -> invalid invalid"""),
        "forged": ("private to its module", """pub proc bad(a:slice<word>, base:word, mid:word, size:word, p?:SearchProbe<word>@a) ok a p err =
  pack p base mid size
  return ok"""),
        "unfinished": ("expected SliceSearch", """pub proc bad(a:slice<word>, p:SearchProbe<word>@a) ok = err =
  locals pos:word found:word
  call slice_search_result<word> a p pos found -> invalid invalid"""),
    }
    lib = 'std.slice_search_by (SearchProbe, SliceSearch, slice_search_answer, slice_search_key_answer, slice_search_result)'
    for name, (diagnostic, body) in cases.items():
        f = tmp / (name + ".vive")
        terminal = "\ninvalid:\n  fault" if name != "forged" else ""
        f.write_text(f"import {lib}\n{body}{terminal}\nend\n")
        result = sp.run([BIN / "vive", "check", f], capture_output=True, text=True)
        assert result.returncode == 1 and diagnostic in result.stderr, (name, result.stderr)
    return len(cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--out", type=Path, help="retain the emitted C, binaries and input corpus")
    args = p.parse_args()
    rows = list(checks())
    corpus = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    if args.out is not None:
        args.out.mkdir(parents=True)
    with (nullcontext(args.out) if args.out is not None else TemporaryDirectory()) as directory:
        tmp = Path(directory)
        (tmp / "inputs").write_text(corpus)
        sp.run([BIN / "vive", "check", SRC], check=True)
        rejected = negatives(tmp)
        unit = sp.check_output([BIN / "nativeC", "export", SRC, "search_trace", "vive_search_trace"])
        (tmp / "unit.c").write_bytes(unit)
        cc = os.environ.get("CC", "cc")
        flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else []
        sp.run([cc, "-O2", "-std=c11", *flags, "-I", CORE / "runtime", tmp / "unit.c", HERE / "host.c",
                "-o", tmp / "native"], check=True)
        sp.run([os.environ.get("RUSTC", "rustc"), "-O", HERE / "stock.rs", "-o", tmp / "stock"], check=True)
        native, stock = (sp.check_output([tmp / name], input=corpus, text=True).splitlines()
                         for name in ("native", "stock"))
        refs = 0
        for row, value, expected in zip(rows, native, stock, strict=True):
            assert value == expected, (row, value, expected)
            verify(row, int(value))
            n, key, mode, ordinal = row
            if n in (0, 1, 4, 17) and key in (1, MAX) and ordinal in (0, 2):
                got = json.loads(sp.check_output([BIN / "nativeC", "reference", SRC, "search_trace",
                                                  *map(str, row), "--fuel", "300000"]))
                assert got == dict(status="ok", result=int(value)), (row, got)
                refs += 1
    print(len(rows), "native and Rust ordinal comparisons,", refs, "Reference,", rejected, "rejected clients")


if __name__ == "__main__":
    main()
