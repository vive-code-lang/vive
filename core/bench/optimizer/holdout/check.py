"""Untimed ABI checks for compaction of adjacent equal words in a copied buffer."""
import argparse
import ctypes
from itertools import groupby
from pathlib import Path

MASK = (1 << 64) - 1
HIGH = 1 << 63
Word = ctypes.c_uint64
Pointer = ctypes.POINTER(Word)


def oracle(words):
    if not words or words[0] > len(words) - 1:
        return None
    keys = [key for key, _ in groupby(words[1:1 + words[0]])]
    digest = len(keys)
    for key in reversed(keys):
        digest = ((digest * 33) & MASK) ^ key
    return digest


CASES = [
    ("null buffer", None),
    ("empty buffer", ()),
    ("zero", (0,)),
    ("zero with padding", (0, MASK, HIGH)),
    ("one", (1, 0)),
    ("one at maximum", (1, MASK)),
    ("one run", (5, 7, 7, 7, 7, 7)),
    ("separated repeats", (7, 7, 7, 2, 7, 7, 9, 9)),
    ("reverse order", (4, 3, 3, 11, 17)),
    ("padding after a run", (3, 5, 5, 3, 3, MASK)),
    ("high bits", (6, HIGH, MASK, 0, MASK, HIGH, HIGH)),
    ("many runs", (129, *((i // 3 * HIGH + i // 5) & MASK for i in range(129)))),
    ("missing payload", (1,)),
    ("short by one", (3, 1, 2)),
    ("high length", (HIGH, 0)),
    ("maximum length", (MASK, 1, 2)),
]


def inside(buffer):
    return ctypes.cast(ctypes.byref(buffer, ctypes.sizeof(Word)), Pointer)


def check(library: Path, symbol: str) -> int:
    lib = ctypes.CDLL(str(library.resolve()))
    fn = getattr(lib, symbol)
    fn.argtypes, fn.restype = [Pointer, ctypes.c_size_t, Pointer], ctypes.c_bool
    configure = lib.holdout_config
    configure.argtypes, configure.restype = [ctypes.c_int], None
    count = 0
    try:
        for deny in (0, 1):
            configure(deny)
            for name, words in CASES:
                data = () if words is None else words
                expected = None if deny else oracle(data)
                source = (Word * (len(data) + 2))(HIGH, *data, MASK)
                ptr = None if words is None else inside(source)
                for sentinel in (0x123456789abcdef0, MASK):
                    result = (Word * 3)(MASK, sentinel, HIGH)
                    ok = fn(ptr, len(data), inside(result))
                    case = (symbol, name, deny, sentinel)
                    assert ok == (expected is not None), case
                    assert tuple(result) == (MASK, sentinel if expected is None else expected, HIGH), case
                    assert tuple(source) == (HIGH, *data, MASK), case
                    count += 1
    finally:
        configure(0)
    return count


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--library", type=Path, required=True)
    cli.add_argument("--symbol", required=True)
    args = cli.parse_args()
    print(f"{args.symbol} passed {check(args.library, args.symbol)} untimed ABI calls")
