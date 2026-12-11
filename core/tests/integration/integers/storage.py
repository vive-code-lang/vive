"""Exercise native integer views, multiple results and guarded writes."""
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from itertools import product
import math
from pathlib import Path
import sys
import tempfile

from check import CORE, HERE, SOURCE

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.scalar_cases import workers


def residue_solutions(root):
    source = CORE / 'std' / 'residue_window.vive'
    high = (1 << 63) - 1
    cases = [(4, 6, 10), (-14, -21, 35), (7, 6, 30), (0, 0, 9), (-32, 20, 128),
             (-high - 1, 19, 1 << 60), (high - 1, high - 1, high)]
    names = ('residue_solve', 'wrapping_residue_solve')
    for name, fn in zip(names, workers(root, source, *names), strict=True):
        fn.argtypes = [c.c_int64] * 3 + [c.POINTER(c.c_int64)] * 2
        fn.restype = c.c_bool
        for invalid in (0, -5):
            at, stride = c.c_int64(3), c.c_int64(8)
            assert not fn(1, 2, invalid, c.byref(at), c.byref(stride))
            assert (at.value, stride.value) == (3, 8)
        for delta, step, m in cases:
            g = math.gcd(step, m)
            first, period = 0, 0
            if delta % g == 0:
                period = m // g
                value = (delta // g) * pow(step // g, -1, period)
                if name == 'wrapping_residue_solve':
                    value = c.c_int64(value).value
                first = value % period
            at, stride = c.c_int64(), c.c_int64()
            assert fn(delta, step, m, c.byref(at), c.byref(stride))
            assert (at.value, stride.value) == (first, period)


def strided_masks(root):
    word = c.c_uint64
    visit, = workers(root, HERE / 'strided-bitmap.vive', 'list_strided_masks')
    visit.argtypes, visit.restype = [c.POINTER(word), c.c_size_t, word, word, word, word], c.c_bool
    maximum = 2**64 - 1
    starts = (0, 7, 63, 64, maximum - 64, maximum - 2, maximum)
    strides = (0, 1, 2, 3, 31, 63, 64, 65, 1 << 63, maximum)
    for first, count, stride, limit in product(starts, (0, 1, 2, 7, 130), strides, (1, 3, 130)):
        masks = {}
        overflow = False
        for i in range(count):
            bit = first + i * stride
            if bit > maximum:
                overflow = True
                break
            index, shift = divmod(bit, 64)
            masks[index] = masks.get(index, 0) | (1 << shift)
        pairs = list(masks.items())[:limit]
        expected = [value for pair in pairs for value in pair]
        words = (word * (len(expected) + 2))()
        ok = visit(words, len(words), first, count, stride, limit)
        assert ok == (not overflow or len(pairs) == limit), (first, count, stride, limit)
        assert list(words) == [*expected, 0, 0], (first, count, stride, limit)


def bitmap_words(root):
    word = c.c_uint64
    span = [c.POINTER(word), c.c_size_t]
    mark, fill, find, once = workers(root, SOURCE, 'mark_interval', 'fill_interval', 'find_interval', 'mark_once')
    mark.argtypes, mark.restype = [*span, word, word], c.c_bool
    initial = (1, 0, 1 << 63)
    for size in range(4):
        for first, stop in [(0, 0), (96, 2), (63, 64), (63, 65), (64, 128), (11, 190)]:
            words = (word * 3)(*initial)
            expected = list(initial)
            for bit in range(first, min(stop, size * 64)):
                expected[bit // 64] |= 1 << (bit % 64)
            ok = mark(words, size, first, stop)
            assert ok == (first >= stop or stop <= size * 64)
            assert list(words) == expected, (size, first, stop)

    fill.argtypes, fill.restype = [*span, word, word, word], c.c_bool
    find.argtypes, find.restype = [*fill.argtypes, c.POINTER(word)], c.c_bool
    maximum = 2**64 - 1
    cells, found = (word * 3)(maximum, maximum, maximum), word()
    assert not fill(cells, 2, 63, 129, 0)
    assert list(cells) == [maximum >> 1, 0, maximum]
    assert fill(cells, 2, 69, 72, 7) and cells[1] == 0xe0
    assert find(cells, 2, 69, 72, 0, c.byref(found)) and not found.value
    assert find(cells, 2, 68, 72, 0, c.byref(found)) and found.value
    assert not find(cells, 2, 63, 129, 1, c.byref(found))
    assert fill(cells, 0, 8, 3, 1)
    assert find(cells, 0, 8, 3, 1, c.byref(found)) and not found.value

    once.argtypes, once.restype = [c.POINTER(c.c_uint8), c.c_size_t, word], c.c_bool
    tags = (c.c_uint8 * 7)(0, 0, 0, 0, 0, 0, 17)
    assert not once(tags, 7, 48) and tags[2] == 0
    assert once(tags, 7, 23) and once(tags, 7, 24)
    assert list(tags) == [128, 0, 1, 0, 0, 1, 17]
    assert not once(tags, 7, 23)

    exchange, contains = workers(root, CORE / 'std/bitmap.vive', 'bitmap_exchange', 'bitmap_contains')
    exchange.argtypes, exchange.restype = [*span, word, word, word, c.POINTER(word)], c.c_bool
    words, prior = (word * 2)(31, 0), word()
    for value, before, after in [(7, 0, 1 << 63), (1, 1, 1 << 63), (0, 1, 0)]:
        assert exchange(words, 2, 63, value, 1, c.byref(prior))
        assert (prior.value, list(words)) == (before, [31, after])
    maximum = 2**64 - 1
    prior.value = 73
    assert not exchange(words, 2, 64, 0, maximum, c.byref(prior))
    assert (prior.value, list(words)) == (73, [31, 0])
    contains.argtypes, contains.restype = [*span, word, word, c.POINTER(word)], c.c_bool
    assert not contains(words, 2, 64, maximum, c.byref(prior))
    assert prior.value == 73


def byte_sets(root):
    word = c.c_uint64
    bits = word * 4
    ptr = c.POINTER(word)
    source = CORE / 'std' / 'byte_set.vive'

    names = ('singleton', 'insert', 'contains', 'translate', 'cover', 'intersects')
    functions = workers(root, source, *('byte_set_' + name for name in names))
    api = dict(zip(names, functions, strict=True))

    def operation(name, *types):
        fn = api[name]
        fn.argtypes, fn.restype = types, c.c_bool
        return fn

    singleton = operation('singleton', word, ptr)
    insert = operation('insert', ptr, word, ptr)
    contains = operation('contains', ptr, word, ptr)
    translate = operation('translate', ptr, word, ptr)
    cover = operation('cover', ptr, word, word)
    intersects = operation('intersects', ptr, word, word, ptr)

    def members(row):
        return {i for i in range(256) if row[i >> 6] & (1 << (i & 63))}

    maximum = 2**64 - 1
    value, one = word(), bits()
    for values in [[], [63, 64, 127, 191, 255, 256, maximum], list(range(0, 256, 3))]:
        row = bits()
        seen = set()
        for item in values:
            assert insert(row, item, value) and value.value == (item % 256 not in seen)
            seen.add(item % 256)
            assert singleton(item, one) and members(one) == {item % 256}
        for n, d in [(0, 1), (1, 63), (3, 64), (7, 127), (63, 4), (256, 0), (maximum, maximum)]:
            moved = bits()
            assert translate(row, d, moved) and members(row) == seen
            expected = {(x + d) % 256 for x in seen}
            assert members(moved) == expected
            expected = {(x + k*d) % 256 for x in expected for k in range(min(n, 256))}
            assert cover(moved, n, d) and members(moved) == expected
            for first in [0, 63, 64, 128, 255, maximum]:
                assert contains(moved, first, value) and value.value == (first % 256 in expected)
                for length in [0, 1, 3, 63, 64, 129, 255, maximum]:
                    hit = any((x - first) % 256 < length for x in expected)
                    assert intersects(moved, first, length, value) and value.value == hit


def limb_remainders(root):
    source = CORE / 'std' / 'word_product.vive'
    u32 = c.c_uint32
    span = [c.POINTER(u32), c.c_size_t]
    array, scalar = workers(root, source, 'limb_remainder', 'limb_remainder_u32')
    array.argtypes, array.restype = span * 3, c.c_bool
    scalar.argtypes, scalar.restype = [*span, u32, c.POINTER(u32)], c.c_bool

    base = 1 << 32

    def encode(value, width):
        return (u32 * width)(*(value >> (32 * i) & (base - 1) for i in range(width)))

    # d = base^3/2 + 1 and x = d-1 have identical leading words.
    # The low limb forces the algorithm to add the divisor back.
    for d in (0, 1, base - 1, base + 1, base**2 // 2 + base - 1, base**3 // 2 + 1, base**3 - 1):
        for x in (0, 1, max(0, d - 1), d, d + 1, base * d - 1 if d else 0, base**8 - 7):
            m, n = ((k.bit_length() + 31) // 32 for k in (x, d))
            a, b = encode(x, m + 1), encode(d, n + 2)
            need = min(m, n)
            for width in (need, need + 2, max(0, need - 1)):
                dst = (u32 * width)(*([17] * width))
                ok = array(dst, width, a, len(a), b, len(b))
                assert ok == (bool(d) and width >= need), (x, d, width)
                expected = list(encode(x % d, width)) if ok else [17] * width
                assert list(dst) == expected, (x, d, width)
            if d < base:
                r = u32(17)
                assert scalar(a, len(a), d, c.byref(r)) == bool(d)
                assert r.value == (x % d if d else 17)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor() as pool:
        root = Path(tmp)
        jobs = [pool.submit(group, root)
                for group in (residue_solutions, strided_masks, bitmap_words, byte_sets, limb_remainders)]
        for job in jobs:
            job.result()
