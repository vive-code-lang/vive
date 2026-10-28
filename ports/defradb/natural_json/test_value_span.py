# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ctypes as C
import sys


def load_scanner(path):
    library = C.CDLL(str(path))
    scanner = library.vive_json_value_span
    scanner.argtypes = [C.c_char_p, C.c_size_t, C.c_uint64, C.c_void_p, C.c_size_t,
                        C.POINTER(C.c_uint64), C.POINTER(C.c_uint64)]
    scanner.restype = C.c_bool
    return scanner


def scan(scanner, text, at=0, capacity=None):
    cap = len(text) if capacity is None else capacity
    scratch = C.create_string_buffer(cap)
    end, kind = C.c_uint64(), C.c_uint64()
    if not scanner(text, len(text), at, scratch, cap, C.byref(end), C.byref(kind)):
        return None
    return end.value, kind.value


def main(scanner):
    for value, kind in [
        (b"null", 1), (b"true", 2), (b"false", 3),
        (b"-0.25E+003", 4), (b"123456789012345678901234567890", 4),
        (b'"a\\n\\uD83D\\uDE03"', 5), ('"Málaga"'.encode(), 5),
        (b'{"a":[true,{"b":null}],"a":0}', 6),
        (b'[ [], {"x": [1e-2, false]}, "x" ]', 7),
    ]:
        src = b"prefix: \t" + value + b" \r,remaining"
        assert scan(scanner, src, 7) == (9 + len(value), kind)
    for bad in [
        b"", b"nul", b"truex", b"false0", b"+1", b"01", b"-", b"1.", b".5", b"1e+",
        b'"\\q"', b'"\\u12xz"', b'"\\uDC00"', b'"unterminated', b'"a\n"', b'"\xff"',
        b"{a:0}", b'{"a" 0}', b'{"a":}', b'{"a":1,}', b"[1,]", b"[1 2]",
        b'[{"a":[0,{"b":2]}]', b'{"a":[true,{"b":0},false]',
    ]:
        assert scan(scanner, bad) is None, bad
    assert scan(scanner, b"null]", capacity=0) == (4, 1)
    assert scan(scanner, b'["abc"]', capacity=4) == (7, 7)
    assert scan(scanner, b'["abc"]', capacity=3) is None
    assert scan(scanner, b"[" * 2048 + b"]" * 2048, capacity=2048) == (4096, 7)
    assert scan(scanner, b"[" * 2048 + b"]" * 2048, capacity=2047) is None
    assert scan(scanner, b" " * 4093 + b"null") is None


if __name__ == "__main__":
    main(load_scanner(sys.argv[1]))
    print("JSON scalar kinds, nested spans, malformed tokens and scratch bounds passed")
