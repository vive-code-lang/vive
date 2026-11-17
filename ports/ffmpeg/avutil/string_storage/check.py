"""Differential for the public string storage, varargs formatting and path APIs."""
import argparse
import ctypes as C
import itertools
import random
from pathlib import Path


def load(path):
    lib = C.CDLL(str(path.resolve()))
    ptr, size = C.c_void_p, C.c_size_t
    for name, args, ret in (
        ('av_strlcpy', [ptr, ptr, size], size), ('av_strlcat', [ptr, ptr, size], size),
        ('av_strlcatf', [ptr, size, C.c_char_p], size), ('av_asprintf', [C.c_char_p], ptr),
        ('av_basename', [ptr], ptr), ('av_dirname', [ptr], ptr),
        ('av_append_path_component', [ptr, ptr], ptr), ('av_strireplace', [ptr, ptr, ptr], ptr),
        ('av_free', [ptr], None), ('av_max_alloc', [size], None),
    ):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, ret
    return lib


def owned(lib, p):
    result = C.string_at(p) if p else None
    lib.av_free(p)
    return result


def copy(lib, name, raw, dest, size):
    text = 48
    buf = (C.c_ubyte * 192)()
    buf[:] = b'!' * len(buf)
    buf[text:text + len(raw)] = raw
    buf[text + len(raw)] = buf[-1] = 0
    address = C.addressof(buf)
    ret = getattr(lib, name)(address + dest, address + text, size)
    return ret, bytes(buf)


def parts(lib, func, path):
    buf = C.create_string_buffer(path) if path is not None else None
    at = C.addressof(buf) if buf is not None else 0
    ptr = getattr(lib, func)(at)
    return (C.string_at(ptr), ptr - at if at and at <= ptr < at + len(buf) else None,
            buf.raw if buf is not None else None)


def format_case(lib, fmt, args, size):
    data = C.create_string_buffer(b'X' * 3, 128)
    ret = lib.av_strlcatf(data, size, fmt, *args)
    return ret, data.raw, owned(lib, lib.av_asprintf(fmt, *args))


def compare(stock, checked):
    rng = random.Random(848)
    buffers = [b'', b'x', b'abc', b'abc\0early', b'Z' * 47]
    buffers += [rng.randbytes(rng.randrange(48)) for _ in range(80)]
    copies = paths = replaces = formats = 0
    for name, data, offset in itertools.product(('av_strlcpy', 'av_strlcat'), buffers,
                                                 (0, 36, 47, 48, 49, 51, 63, 100)):
        for size in {0, 1, 2, 7, len(data), len(data) + 1, 62}:
            want, got = (copy(lib, name, data, offset, size) for lib in (stock, checked))
            if want != got:
                raise ValueError((name, data, offset, size, want[0], got[0]))
            copies += 1
    names = (None, b'', b'/', b'//', b'\\', b':', b'C:', b'C:x', b'x/y', b'x/y/',
             b'/home', b'c:/x', b'c:\\a/b:c', b' a ', b'\x80\xff')
    for name, p in itertools.product(('av_basename', 'av_dirname'), names):
        a, b = (parts(lib, name, p) for lib in (stock, checked))
        if a != b:
            raise ValueError((name, p, a, b))
        paths += 1
    for first, last in itertools.product(names, names):
        a, b = (owned(lib, lib.av_append_path_component(first, last)) for lib in (stock, checked))
        if a != b:
            raise ValueError(('av_append_path_component', first, last, a, b))
        paths += 1
    for src, pattern, replacement in itertools.product(
            (b'', b'aaAABAa', b'\x80Aa\xff', b'aaa' * 800), (b'a', b'Aa', b'aba', b'\xff'),
            (b'', b'AB', b'\x80')):
        a, b = (owned(lib, lib.av_strireplace(src, pattern, replacement)) for lib in (stock, checked))
        if a != b:
            raise ValueError(('av_strireplace', src, pattern, replacement))
        replaces += 1
    for fmt, args in ((b'%s:%06d', (C.c_char_p(b'Xy'), C.c_int(-73))),
                      (b'%.*s %% %llu', (C.c_int(3), C.c_char_p(b'phrase'), C.c_ulonglong(2**63))),
                      (b'%lc', (C.c_uint(0xd800),)), (b'', ())):
        for size in (0, 1, 3, 4, 7, 32, 64):
            a, b = (format_case(lib, fmt, args, size) for lib in (stock, checked))
            if a != b:
                raise ValueError(('format', fmt, size, a, b))
            formats += 1
    for lib in (stock, checked):
        lib.av_max_alloc(1)
        try:
            if lib.av_append_path_component(b'a', b'b') or lib.av_asprintf(b'abc'):
                raise ValueError('allocation refused')
        finally:
            lib.av_max_alloc(2147483647)
    print(f'{copies} in-place/disjoint copies, {paths} path operations, {replaces} replacements, '
          f'{formats} variadic formatting cases and allocator refusal matched')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('stock', type=Path)
    cli.add_argument('checked', type=Path)
    args = cli.parse_args()
    compare(load(args.stock), load(args.checked))
