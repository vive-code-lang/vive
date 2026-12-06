"""Exercise all three exits of a masked scan with live frame words."""
import ctypes
from itertools import product
import os
from pathlib import Path
import subprocess


def check_packed(core, out):
    word = ctypes.c_uint64
    wrap = (1 << 64) - 1
    source = Path(__file__).with_name("packed_predicates.vive")
    limits = [(2, 0x7f80), (4, 0), (8, 0x7fefffffffffffff)]
    for (width, bound), order in product(limits, ("little", "big")):
        name = f"probe{width * 8}" + ("be" if order == "big" else "")
        c = out / (name + ".c")
        lib = out / (name + ".so")
        with c.open("w") as file:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", source, name, "vive_probe"],
                           check=True, stdout=file)
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-fPIC", "-shared",
                        "-I", core / "runtime", c, "-o", lib], check=True)
        fn = ctypes.CDLL(str(lib)).vive_probe
        fn.restype = ctypes.c_bool
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t] + [word] * 4 + [ctypes.POINTER(word)] * 5
        sign = 1 << (width * 8 - 1)

        def expected(data, row, stride, start, count):
            offset, field, bits = 71, 73, 79
            i = start
            while i < count:
                offset = ((row * stride + i) * width) & wrap
                if offset + width > len(data):
                    return 2, i, offset, field, bits
                field = int.from_bytes(data[offset:offset+width], order)
                bits = field & (sign - 1)
                if bits > bound:
                    return 1, i, offset, field, bits
                i += 1
            return 0, i, offset, field, bits

        args = [(0, 1, 0, 65), (1, 3, 0, 33), (0, 1, 4, 4),
                (wrap, 3, 3, 70), (wrap, 3, 0, 40), (5, 1, wrap-4, wrap)]
        for hit in [0, 1, 2, 15, 16, 17, 31, 32, 47, 55, 62, 64, 65]:
            # Alternate signs and include consecutive hits. Position 65
            # leaves the predicate false throughout.
            data = b"".join((bound + (j == hit or j == hit + 1) + sign * (j % 2)).to_bytes(width, order)
                            for j in range(65))
            for length in [0, width-1, width, 3*width, 16*width-1, 16*width, 33*width+1, 56*width+1, len(data)]:
                for params in args:
                    want = expected(data[:length], *params)
                    returns = [word() for _ in want]
                    assert fn(data, length, *params, *(ctypes.byref(x) for x in returns))
                    got = tuple(x.value for x in returns)
                    assert got == want, (name, hit, length, params, got, want)
