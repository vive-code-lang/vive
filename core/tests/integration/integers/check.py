"""Compare mathematical integers with Reference and the emitted C status ABI."""
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from itertools import product
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'kernels.vive'
i8, i16, i32, i64 = c.c_int8, c.c_int16, c.c_int32, c.c_int64
u8, u16, u32, u64 = c.c_uint8, c.c_uint16, c.c_uint32, c.c_uint64


def compile_probe(root, name, input_source):
    source = root / (name + '.c')
    library = root / (name + '.so')
    source.write_bytes(subprocess.check_output([NATIVE, 'export', input_source, name, 'vive_probe']))
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', source, '-o', library], check=True)
    return c.CDLL(str(library)).vive_probe


def cover(name, claim):
    report, = json.loads(subprocess.check_output([VIVE, 'coverage', SOURCE, name]))['exports']
    proof = report['proofs'][claim]
    assert proof['status'] == 'proved', proof


def exercise(root, name, inputs, output, cases, input_source=SOURCE):
    fn = compile_probe(root, name, input_source)
    fn.argtypes, fn.restype = [*inputs, c.POINTER(output)], c.c_bool
    for *args, expected in cases:
        result = output(73)
        ok = fn(*args, c.byref(result))
        assert (ok, result.value) == (expected is not None, expected if ok else 73), (name, args)
        ref = json.loads(subprocess.check_output([VIVE, 'run', input_source, name, *map(str, args)]))
        assert ref['result'] == expected, (name, args, ref)
    return fn


def residue_windows(root):
    source = CORE / 'std' / 'residue_window.vive'
    words = [c.c_uint64] * 5
    samples = [(8, 4, 8, 11, 7), (38, 22, 18, 15, 4), (7, 6, 31, 12, 1),
               (13, 0, 17, 11, 3), (1, 2, 0, 9, 11), (5, 3, 10, 6, 0)]
    samples.extend([(25, 20, 140, 64, 2), (15, 12, 73, 128, 2)])
    cases = []
    for b, d, n, m, w in samples:
        hits = sum((b + i * d) % m < w for i in range(n))
        cases.append((b, d, n, m, w, hits))
    # A step of -2 permutes the odd modulus. Every residue is visited once.
    m = (1 << 64) - 1
    cases.extend([(m - 1, m - 2, m, m, 23, 23), (0, 1, 2, 0, 3, None)])
    exercise(root, 'residue_count', words, c.c_uint64, cases, source)
    probes = [(*args, None if hits is None else int(hits > 0)) for *args, hits in cases]
    exercise(root, 'residue_any', words, c.c_uint64, probes, source)


def residue_solutions(root):
    source = CORE / 'std' / 'residue_window.vive'
    high = (1 << 63) - 1
    cases = [(4, 6, 10), (-14, -21, 35), (7, 6, 30), (0, 0, 9), (-32, 20, 128),
             (-high - 1, 19, 1 << 60), (high - 1, high - 1, high)]
    for name in ('residue_solve', 'wrapping_residue_solve'):
        fn = compile_probe(root, name, source)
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
    visit = compile_probe(root, 'list_strided_masks', HERE / 'strided-bitmap.vive')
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
    mark = compile_probe(root, 'mark_interval', SOURCE)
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

    fill = compile_probe(root, 'fill_interval', SOURCE)
    fill.argtypes, fill.restype = [*span, word, word, word], c.c_bool
    find = compile_probe(root, 'find_interval', SOURCE)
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

    once = compile_probe(root, 'mark_once', SOURCE)
    once.argtypes, once.restype = [c.POINTER(c.c_uint8), c.c_size_t, word], c.c_bool
    tags = (c.c_uint8 * 7)(0, 0, 0, 0, 0, 0, 17)
    assert not once(tags, 7, 48) and tags[2] == 0
    assert once(tags, 7, 23) and once(tags, 7, 24)
    assert list(tags) == [128, 0, 1, 0, 0, 1, 17]
    assert not once(tags, 7, 23)

    exercise(root, 'shared_seat', [word, word], word, [
        (65, 3, 1), (127, 127, 1), (63, 127, None), (128, 3, None)])

    exchange = compile_probe(root, 'bitmap_exchange', CORE / 'std' / 'bitmap.vive')
    exchange.argtypes, exchange.restype = [*span, word, word, word, c.POINTER(word)], c.c_bool
    words, prior = (word * 2)(31, 0), word()
    for value, before, after in [(7, 0, 1 << 63), (1, 1, 1 << 63), (0, 1, 0)]:
        assert exchange(words, 2, 63, value, 1, c.byref(prior))
        assert (prior.value, list(words)) == (before, [31, after])
    maximum = 2**64 - 1
    prior.value = 73
    assert not exchange(words, 2, 64, 0, maximum, c.byref(prior))
    assert (prior.value, list(words)) == (73, [31, 0])
    contains = compile_probe(root, 'bitmap_contains', CORE / 'std' / 'bitmap.vive')
    contains.argtypes, contains.restype = [*span, word, word, c.POINTER(word)], c.c_bool
    assert not contains(words, 2, 64, maximum, c.byref(prior))
    assert prior.value == 73

    exercise(root, 'sum_shifts', [word, word], word, [(7, 1, 4)])
    exercise(root, 'edge_intersection', [word, word], word, [(61, 64, 7 << 61)])


def byte_sets(root):
    word = c.c_uint64
    bits = word * 4
    ptr = c.POINTER(word)
    source = CORE / 'std' / 'byte_set.vive'

    def operation(name, *types):
        fn = compile_probe(root, 'byte_set_' + name, source)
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
    array = compile_probe(root, 'limb_remainder', source)
    array.argtypes, array.restype = span * 3, c.c_bool
    scalar = compile_probe(root, 'limb_remainder_u32', source)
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


def byte_lanes(root, name, lanes):
    word = c.c_uint64
    value = 0x8d3ca17e509b62f4
    for op in ('gather', 'spread'):
        cases = []
        for width in range(9):
            read, write = (8, width) if op == 'gather' else (width, 8)
            mask = (1 << width) - 1
            packed = sum(((value >> (i * read)) & mask) << (i * write) for i in range(lanes))
            cases.append((value, width, packed))
        cases.append((value, 9, None))
        exercise(root, f'bits_{op}_{name}', [word, word], word, cases, CORE / 'std/bit_unpack.vive')


def strided_fields(root, carrier, size):
    word = c.c_uint64
    value = 0xf731054e19b2cda9
    shapes = [(1, 1, 1), (1, 4, 1), (1, 8, 1), (0, 4, 1), (3, 2, 1), (4, 4, 2),
              (2, 8, 6), (2, 8, 0), (65, 2, 1), (1, 128, 7)]
    cases = [(value, 1, 0, 1, 1, None)]
    for width, stride, kept in shapes:
        field = min(1 << (max(width, 1) - 1).bit_length(), size // stride)
        positions = [bit for bit in range(size) if field and bit // field % stride < kept]
        gather = sum(((value >> bit) & 1) << i for i, bit in enumerate(positions))
        spread = sum(((value >> i) & 1) << bit for i, bit in enumerate(positions))
        cases.extend([(value, width, stride, kept, 1, gather), (value, width, stride, kept, 0, spread)])
    exercise(root, f'strided_{carrier}', [word] * 5, word, cases, HERE / 'strided-bitmap.vive')


def integer_bounds(root):
    exercise(root, 'lower_bound', [u64], i64, [(1, -40), (0, -2**63)])
    exercise(root, 'upper_bound', [u64], u64, [(2**64 - 1, 100), (0, 2**32 - 1)])
    exercise(root, 'projected_bound', [u64], u64, [(9, 2**64 - 10), (0, 2**64 - 1)])
    exercise(root, 'truncate', [u64], u64, [(2**64 - 1, 2**32 - 1)])
    exercise(root, 'lookup', [u8, u16], u64, [(2, 256, 90), (3, 1, None), (0, 0, None)])
    exercise(root, 'slot_value', [u8, u64], u64, [(254, 1, 9), (255, 0, 9), (255, 1, None)])
    cover('slot_value', 'sourceEvaluation')
    exercise(root, 'position', [i16], u64, [(-1, None), (0, None), (255, 255), (256, None)])
    exercise(root, 'ranked', [i32, i32], u64, [(-4, 0, 0), (3, -2, 2), (-7, -7, 1)])


def member_values(root):
    exercise(root, 'member_step', [i16], i16, [(-8, -7), (-3, -2), (-1, 0), (-4, None), (8, 9), (32767, None)])
    cover('next_step', 'sourceFramed')
    exercise(root, 'next_step', [i64, i16], i16, [
        (-2**63, -2, -1), (0, 32767, 1), (0, -1, 1), (1, -1, None),
    ])
    exercise(root, 'sampled', [u64, u64], u64, [(3, 0, 34), (3, 1, 34)])
    exercise(root, 'byte_class', [u8], u64, [(6, 1), (7, 0), (127, 0), (128, 2), (255, 3)])
    exercise(root, 'compare_score', [u8, i16], u64, [(255, -1, 2), (255, 255, 1), (0, 256, 0)])
    exercise(root, 'above_floor', [i8, i16], u64, [(-40, -39, 1), (-1, -2, 0)])


def mixed_widths(root):
    exercise(root, 'raise_floor', [i8, i16], i16, [(-128, -129, -128), (-1, 256, 256), (127, 127, 127)])
    exercise(root, 'combine', [u8, i16], i16, [(0, -2, -1), (250, 1, 6), (255, -10, None), (1, 32767, None)])
    exercise(root, 'flagged_step', [u8], u64, [(0, 1), (254, 256), (255, None)])
    exercise(root, 'combine_scores', [i8, i32], i32, [(34, -10, 14), (99, 2, None), (75, 20, None)])
    exercise(root, 'advance_byte', [i8, u64], i16, [(127, 1, -128), (-1, 0, -1), (-1, 1, 0)])
    exercise(root, 'difference', [i16, i16], i16, [(8, 11, -3), (8, 6, -1), (-32768, 1, None)])
    exercise(root, 'shift', [i32, i32], i32, [(-1, 31, -2**31), (1, 31, None), (0, -1, None)])
    exercise(root, 'magnitude', [i8], u8, [(127, 127), (-1, None)])
    exercise(root, 'negative', [u32], i8, [(127, 127), (128, None)])


def score_updates(root):
    exercise(root, 'negative_cap', [i64, i8], i64, [
        (-2**63, -128, -2**63), (0, -128, -16), (-1, -9, -9), (2**63 - 1, 127, -1),
    ])
    exercise(root, 'lower_bound_pair', [i16, u8], i32, [(-1234, 255, -1234), (256, 255, 255)])
    exercise(root, 'higher_score', [i8, i8], i8, [(-40, -1, -1), (100, -1, 100)])
    update = exercise(root, 'update', [i8, i8], i32, [(34, -40, -6), (100, 1, None)])
    result = i32(73)
    assert not update(101, -40, c.byref(result)) and result.value == 73
    exercise(root, 'update_or_keep', [i8, i8], i64, [(34, -40, -6), (100, 1, 100)])
    exercise(root, 'same_on_overflow', [i8, i8], i8, [(125, 3, 125), (125, 2, 127)])


def products_and_quotients(root):
    exercise(root, 'wrapping', [u16, u16], u16, [(65535, 65535, 1)])
    exercise(root, 'unsigned', [u64, u64], u64, [(2**64 - 1, 1, 2**64 - 1), (2**63, 2, None)])
    exercise(root, 'quotient', [i64, i64], i64, [(-9, 2, -4), (-2**63, -1, None), (1, 0, None)])
    exercise(root, 'remainder', [i64, i64], i64, [(-9, 2, -1), (-2**63, -1, 0)])
    for name, width in [('signed_divmod', 64), ('signed_divmod32', 32)]:
        minimum = -2**(width-1)
        cases = [(1, (1 << width) % 2**64, 0, None)]
        for a, b, q, r in [(minimum, -1, minimum, 0), (-9, 2, -4, -1), (9, -2, -4, 1)]:
            for part, value in enumerate((q, r)):
                cases.append((a % 2**width, b % 2**width, part, value % 2**64))
        exercise(root, 'result_' + name, [u64, u64, u64], u64, cases)


def wide_division(root):
    cases = [(0, 1, 0, 0, None), (7, 0, 7, 0, None)]
    # Exercise normalization and the two-step correction of a trial digit.
    for d in [1, 3, 2**32, 0x80000000ffffffff, 2**64 - 1]:
        for lo in (0, 2**64 - 1):
            hi = d - 1
            for part, value in enumerate(divmod((hi << 64) + lo, d)):
                cases.append((hi, lo, d, part, value))
    exercise(root, 'result_wide_divmod', [u64]*4, u64, cases)


def random_words(root):
    exercise(root, 'splitmix64_mix', [u64], u64, [
        (0, 0), (0x9e3779b97f4a7c15, 0xe220a8397b1dcdaf),
        (2**64 - 1, 0xb4d055fcf2cbbd7b), (0x0123456789abcdef, 0xb2c058e4ebb5112c),
    ])
    # Random123 v1.14.0 tests/kat_vectors, philox4x32 10.
    exercise(root, 'philox_matches', [u64]*7, u64, [
        (0, 0, 0,
         0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8, 1),
        (2**64 - 1, 2**64 - 1, 2**64 - 1,
         0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd, 1),
        (0x85a308d3243f6a88, 0x0370734413198a2e, 0x299f31d0a4093822,
         0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1, 1),
    ])
    limit = 2**64 - 1
    exercise(root, 'philox_sample', [u64]*7, u64, [
        (0, 0, 0, 12, 2, 0, 0, 0xbc57ac4c),
        (limit, limit, limit, 16, 0, 1, 3, 0x6d5451fd),
        # Carry into the all-zero counter on a clipped edge and in the dense interior.
        (limit, limit, 0, 20, 3, 0, 1, 0x6627e8d5),
        (limit - 8, limit, 0, 272, 1, 0, 35, 0x6627e8d5),
        (limit - 8, limit, 0, 272, 0, 1, 39, 0x9b00dbd8),
        (0, 0, 0, 0, 3, 0, 0, 0),
        (0, 0, 0, 0, 4, 0, 0, None),
        (0, 0, 0, 3, 0, 0, 0, None),
        (0, 0, 0, 12, 0, 1, 0, None),
    ])


def invalid_inputs(root):
    example = root / 'invalid.vive'
    # The sign must have a magnitude in both source and command-line input.
    argument = subprocess.run([VIVE, 'run', SOURCE, 'difference', '-', '1'], capture_output=True)
    assert argument.returncode == 1 and b'expected a decimal' in argument.stderr
    for text in ['proc bad in x?:range<-,1> ok x err -\n  int.set x 0\n  return ok\nend',
                 'proc bad in x?:i16 ok x err -\n  int.set x -\n  return ok\nend',
                 'type Bad = range<0,256,u8>', 'fn bad(x:i16) -> y:i8 = x',
                 'type T = u8\nprivate fn pass<T>(take x:T) -> y:T = move x\n'
                 'fn bad(val x:i64) -> out:u16 = pass(move x)?',
                 'fn bad() -> y:i8 = u8.max',
                 'fn bad(x:i16) -> y:word = x', 'fn bad(x:u8) -> y:i8 = x',
                 'fn bad(x:word) -> r:word = x in [1 -1]',
                 'fn bad(x:i8) -> r:word = x in "A"',
                 'fn bad(a:i8, b:u8) -> result:i16 = min(a b)',
                 'fn bad(a:u64, b:i64) -> result:i64 = max(a b)',
                 'fn bad(a:u8, b:i8) -> result:bool = a < b',
                 'fn bad(a:u8, b:i8) -> result:i16 = a + b',
                 'fn bad(a:u8, b:word) -> result:word = a << b',
                 'record Row id:word derive copy forget\nrecord Col id:word derive copy forget\n'
                 'fn bad(row:Row, col:Col) -> result:bool = row == col',
                 'fn bad() -> y:i8 = 128', 'fn bad(x:range<0,9>) -> y:range<0,9> = x +% 1']:
        example.write_text(text + '\n')
        check = subprocess.run([VIVE, 'check', example], capture_output=True)
        assert check.returncode == 1, text


def run(group, *args):
    with tempfile.TemporaryDirectory(prefix=f'vive-{group.__name__}-') as tmp:
        group(Path(tmp), *args)


def main():
    groups = (residue_windows, residue_solutions, bitmap_words, strided_masks, byte_sets, limb_remainders,
              integer_bounds, member_values, mixed_widths, score_updates, products_and_quotients,
              wide_division, random_words, invalid_inputs)
    with ThreadPoolExecutor() as pool:
        jobs = [pool.submit(run, strided_fields, carrier, size)
                for carrier, size in (('word', 64), ('u32', 32), ('u16', 16), ('u8', 8))]
        jobs.extend(pool.submit(run, byte_lanes, name, lanes) for name, lanes in (('lanes32', 4), ('lanes', 8)))
        jobs.extend(pool.submit(run, group) for group in groups)
        for job in jobs:
            job.result()
    print('Fixed and refined integer cases agree in Reference and native C.')


if __name__ == '__main__':
    main()
