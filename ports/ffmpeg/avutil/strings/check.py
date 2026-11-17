"""Check libavutil string search offsets, comparison values, and UTF-8 cursor effects."""
import argparse
import ctypes as C
import itertools
import random
from pathlib import Path


def load(path):
    lib = C.CDLL(str(path.resolve()))
    p, n = C.c_void_p, C.c_size_t
    for name in ('av_strstart', 'av_stristart'):
        getattr(lib, name).argtypes = [p, p, C.POINTER(p)]
    for name, args in (('av_stristr', [p, p]), ('av_strnstr', [p, p, n])):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, p
    for name, args in (('av_strcasecmp', [p, p]), ('av_strncasecmp', [p, p, n]),
                       ('av_match_name', [p, p]), ('av_match_list', [p, p, C.c_ubyte])):
        getattr(lib, name).argtypes = args
    lib.av_utf8_decode.argtypes = [C.POINTER(C.c_int32), C.POINTER(p), p, C.c_uint]
    return lib


def observe(lib, s, needle, limit):
    buf = C.create_string_buffer(s)
    address = C.addressof(buf)
    result = []
    for name in ('av_strstart', 'av_stristart'):
        end = C.c_void_p(address - 8)
        result.append((getattr(lib, name)(address, needle, C.byref(end)), end.value - address))
    for name, args in (('av_stristr', ()), ('av_strnstr', (limit,))):
        hit = getattr(lib, name)(address, needle, *args)
        result.append(None if hit is None else hit - address)
    return (*result, lib.av_strcasecmp(address, needle), lib.av_strncasecmp(address, needle, limit))


def scalar(lib, data, n, flags):
    buf = C.create_string_buffer(data)
    addr = C.addressof(buf)
    p, cp = C.c_void_p(addr), C.c_int32(-12345)
    status = lib.av_utf8_decode(C.byref(cp), C.byref(p), addr + n, flags)
    return status, cp.value, p.value - addr


def extended_utf8(value, n):
    if n == 1:
        return bytes([value])
    tail = []
    for _ in range(n - 1):
        tail.append(128 | (value & 63))
        value >>= 6
    return bytes([((255 << (8 - n)) & 255) | value, *reversed(tail)])


def check(stock, checked):
    rng = random.Random(1993)
    pairs = [(b'ab\0CdE', b'Cd'), (b'', b''), (b'xy', b'xyz'),
             (bytes(range(256)), b'\xfe\xff')]
    for _ in range(800):
        s = bytes(rng.choice(b'aB!?\x7f\xff\x80\0') for _ in range(rng.randrange(36)))
        a, b = sorted((rng.randrange(len(s) + 1), rng.randrange(len(s) + 1)))
        token = s[a:b]
        pairs.append((s, token.swapcase() if rng.randrange(2) else token))
    search = lists = utf8 = 0
    for s, pattern in pairs:
        for n in {0, len(s) // 2, len(s)}:
            expected, got = (observe(lib, s, pattern, n) for lib in (stock, checked))
            if got != expected:
                raise ValueError(('search', s, pattern, n, expected, got))
            search += 1
    samples = (None, b'', b',', b',,', b'ALL', b'all', b'Ab', b'aB', b'-Ab', b'Ab,B', b'-ALL,Ab',
               b'-Ab,ALL', b'Ab,', b',Ab', b'\xff', b'-\xff,x', b'|,,|')
    for a, b in itertools.product(samples, samples):
        for sep in (44, 124, 255):
            expected, got = ((lib.av_match_name(a, b), lib.av_match_list(a, b, sep))
                             for lib in (stock, checked))
            if got != expected:
                raise ValueError(('list', a, b, sep, expected, got))
            lists += 1
    encoded = {bytes([i]) for i in range(256)}
    for head, next_byte in itertools.product(range(0xc0, 256), (0, 65, 127, 128, 191, 192, 255)):
        encoded.add(bytes([head, next_byte, 128, 191, 129, 190]))
    for code in (0, 9, 13, 31, 32, 127, 128, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdfff, 0xe000,
                 0xfffd, 0xfffe, 0xffff, 0x10000, 0x10ffff, 0x110000, 0x1fffff, 0x200000,
                 0x3ffffff, 0x4000000, 0x7fffffff):
        for width, bits in enumerate((7, 11, 16, 21, 26, 31), start=1):
            if code < (1 << bits):
                encoded.add(extended_utf8(code, width))
    for data in sorted(encoded):
        for n, flags in itertools.product({0, 1, len(data) - 1, len(data)}, range(16)):
            expected, got = (scalar(lib, data, n, flags) for lib in (stock, checked))
            if got != expected:
                raise ValueError(('UTF-8', data, n, flags, expected, got))
            utf8 += 1
    print(f'{search} prefix/search/compare cases, {lists} list/name pairs and {utf8} UTF-8 calls matched')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('checked', type=Path)
    args = p.parse_args()
    check(load(args.stock), load(args.checked))
