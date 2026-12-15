"""Exercise all three exits of a masked scan with live frame words."""
import ctypes
from itertools import product
import os
from pathlib import Path

from native_workers import load_workers


def check_packed(core, out):
    word = ctypes.c_uint64
    wrap = (1 << 64) - 1
    source = Path(__file__).with_name("packed_predicates.vive")

    packed = load_workers(core, os.environ.get("CC", "cc"), out, source, prefix="vive_predicate_")

    def load(name, inputs, outputs, library=packed):
        fn = getattr(library, "vive_predicate_" + name)
        fn.restype = ctypes.c_bool
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t] + [word] * inputs + [ctypes.POINTER(word)] * outputs
        return fn

    # Descending byte thresholds alternate between advancing and stopping.
    source = out / "odd.vive"
    choices = "".join(f"  lt v {k} else {'bump' if k % 2 else 'done'}\n" for k in range(256, 0, -1))
    source.write_text(f"""pub proc odd in data:bytes count:word result?:word ok = result err =
  locals i:word v:word
  set i 0
head:
  lt i count else done
  bytes.load v data i ?
{choices}done:
  set result i
  return ok
bump:
  add i i 1
  jump head
end

pub fn parity(data:bytes, count bound:word) -> result:word
  bits := 0
  i := 0
  while i < count
    v := data[i]
    if v < bound && ((v < 32 && v > 8) || v == count)
      v = 1
    else
      v = 0
    bits = bits ^ (v & 1)
    i++
  return bits
""")
    chain = load_workers(core, os.environ.get("CC", "clang"), out, source, prefix="vive_predicate_")
    odd = load("odd", 1, 1, chain)
    parity = load("parity", 2, 1, chain)
    for x in range(256):
        end = word()
        assert odd(bytes([1, x]), 2, 2, ctypes.byref(end)) and end.value == 1 + x % 2

        # The grouped condition reads v before assigning its bit to v.
        for bound in (16, wrap):
            got = word()
            assert parity(bytes([x, 0, 0, 0, 0]), 5, 5, bound, ctypes.byref(got))
            assert got.value == (x < bound and (8 < x < 32 or x == 5))

    space = load("whitespace", 1, 1)
    prefix = b"x " + b"\t\n\v\f\r  " * 3
    for suffix in (b"", b"\x08 ", b"\x0e", b"y "):
        data, end = prefix + suffix, word()
        assert space(data, len(data), 1, ctypes.byref(end)) and end.value == len(prefix)

    control = load("first_control", 2, 1)
    for first in range(406):
        data = (b" " * first + b"\x1f" + b" " * 405)[:405]
        for start, stop in ((0, 405), (3, 388), (3, 412)):
            hit = data.find(b"\x1f", start, stop)
            at = word()
            ok = control(data, len(data), start, stop, ctypes.byref(at))
            assert ok == (hit >= 0 or stop <= len(data))
            if ok:
                assert at.value == (stop if hit < 0 else hit)

    byte = load("probe8", 3, 3)
    for key in (37, 256):
        for size in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 63):
            for miss in range(size + 1):
                data = bytes(37 + (i == miss) for i in range(size))
                for start, count in ((0, size), (1, size + 1), (size + 1, size), (size, wrap)):
                    i, last = start, 73
                    status = 0
                    while i < count:
                        if i >= size:
                            status = 2
                            break
                        last = data[i]
                        if last != key:
                            status = 1
                            break
                        i += 1
                    code, index, raw = word(), word(), word()
                    assert byte(data, size, key, start, count, ctypes.byref(code), ctypes.byref(index), ctypes.byref(raw))
                    assert (code.value, index.value, raw.value) == (status, i, last)

    limits = [(2, 0x7f80), (4, 0), (8, 0x7fefffffffffffff)]
    for (width, bound), order in product(limits, ("little", "big")):
        name = f"probe{width * 8}" + ("be" if order == "big" else "")
        fn = load(name, 4, 5)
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
