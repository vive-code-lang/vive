"""Check native colang_index shared objects against an independent cursor oracle."""

import ctypes as C
from itertools import product
from pathlib import Path
import sys


def expected(data, capacity):
    pos, indices = 0, []
    while pos < len(data):
        end = pos + 1 + data[pos]
        if end > len(data):
            return 1, pos, indices
        if len(indices) == capacity:
            return 2, pos, indices
        indices.append(pos)
        pos = end
    return 0, pos, indices


def inputs():
    for n in range(6):
        for values in product((0, 1, 2, 255), repeat=n):
            yield bytes(values)
    for width in range(256):
        packet = bytes([0, 1, 255, width]) + bytes(range(width))
        yield packet
        if width:
            yield packet[:-1]
    for n in (31, 32, 127, 255, 256, 257):
        yield bytes(n)


def validate(paths):
    functions = []
    for path in paths:
        kernel = C.CDLL(str(Path(path).resolve())).colang_index
        kernel.argtypes = [C.c_void_p, C.c_size_t, C.c_void_p, C.c_size_t, C.c_void_p, C.c_void_p]
        kernel.restype = C.c_uint32
        functions.append((path, kernel))

    samples = 0
    word = C.c_size_t
    for data in inputs():
        _, _, complete = expected(data, len(data))
        count = len(complete)
        capacities = {0, 1, 2, max(0, count - 1), count, count + 1}
        for capacity in sorted(capacities):
            status, pos, indices = expected(data, capacity)
            input_bytes = b"\xa5" + data + b"\x5a"
            sentinels = [word(-1).value - i for i in range(capacity + 2)]
            wanted = sentinels.copy()
            wanted[1:1 + len(indices)] = indices
            for null_src, null_dst in product((False,) if data else (False, True),
                                              (False,) if capacity else (False, True)):
                samples += 1
                for path, kernel in functions:
                    source = (C.c_ubyte * len(input_bytes)).from_buffer_copy(input_bytes)
                    output = (word * len(sentinels))(*sentinels)
                    written, offset = word(-1), word(-1)
                    result = kernel(None if null_src else C.byref(source, 1), len(data),
                                    None if null_dst else C.byref(output, C.sizeof(word)), capacity,
                                    C.byref(written), C.byref(offset))
                    if ((result, written.value, offset.value) != (status, len(indices), pos)
                            or output[:] != wanted or bytes(source) != input_bytes):
                        raise AssertionError((path, data, capacity, null_src, null_dst,
                                              result, written.value, offset.value, output[:]))
    return samples


if __name__ == "__main__":
    if len(sys.argv) == 1:
        sys.exit("Usage: python3 boundary.py shared-object [shared-object ...]")
    count = validate(sys.argv[1:])
    print(f"{count} boundary cases passed per implementation")
