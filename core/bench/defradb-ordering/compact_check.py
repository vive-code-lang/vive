"""Check the compact Core source against the independent original-string corpus."""

import argparse
import ctypes
import json
from pathlib import Path


def encode(case):
    symbols = {}

    def symbol(name):
        return symbols.setdefault(name, len(symbols))

    order = [(symbol(path[0]) << 2 if path else 0)
             | (int(len(path) != 1) << 1) | int(desc)
             for path, desc in case["order"]]
    index = [(symbol(name) << 2) | int(desc) for name, desc in case["index"]]
    return [len(order), len(index), *order, *index]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, required=True)
    args = parser.parse_args()
    library = ctypes.CDLL(str(args.library.resolve()))
    call = library.vive_ordering_compact
    call.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t,
                     ctypes.POINTER(ctypes.c_uint64)]
    call.restype = ctypes.c_bool
    count = 0
    with args.corpus.open() as incoming:
        for line in incoming:
            case = json.loads(line)
            words = encode(case)
            data = (ctypes.c_uint64 * len(words))(*words)
            result = ctypes.c_uint64(2**64 - 1)
            ok = call(data, len(words), ctypes.byref(result))
            usable, reverse = case["expected"]
            expected = 1 + int(reverse) if usable else 0
            assert ok and result.value == expected, (case, ok, result.value)
            assert list(data) == words, case
            count += 1
    print(f"{count} compact cases passed; input unchanged")


if __name__ == "__main__":
    main()
