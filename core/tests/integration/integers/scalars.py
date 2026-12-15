"""Compare integer oracles against typed Reference calls and native C."""
import ctypes as c
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from check import CORE, HERE, SOURCE

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.scalar_cases import Probe, check_probes

i8, i16, i32, i64 = c.c_int8, c.c_int16, c.c_int32, c.c_int64
u8, u16, u32, u64 = c.c_uint8, c.c_uint16, c.c_uint32, c.c_uint64


def residue_windows():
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
    yield Probe('residue_count', words, c.c_uint64, cases, source)
    probes = [(*args, None if hits is None else int(hits > 0)) for *args, hits in cases]
    yield Probe('residue_any', words, c.c_uint64, probes, source)
    yield Probe('binary_inverse', [u64, u64], u64, [(18, 256, 57), (m, 1 << 63, m >> 1)], SOURCE)


def bitmap_scalars():
    word = c.c_uint64
    yield Probe('shared_seat', [word, word], word, [
        (65, 3, 1), (127, 127, 1), (63, 127, None), (128, 3, None)])
    yield Probe('sum_shifts', [word, word], word, [(7, 1, 4)])
    yield Probe('edge_intersection', [word, word], word, [(61, 64, 7 << 61)])


def byte_lanes(name, lanes):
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
        yield Probe(f'bits_{op}_{name}', [word, word], word, cases, CORE / 'std/bit_unpack.vive')


def strided_fields(carrier, size):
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
    yield Probe(f'strided_{carrier}', [word] * 5, word, cases, HERE / 'strided-bitmap.vive')


def integer_bounds():
    yield Probe('flip_byte', [u8], u8, [(0, 255), (255, 0)], HERE / 'generic.vive')
    yield Probe('flip_word', [u64], u64, [(1, 2**64 - 2)], HERE / 'generic.vive')
    yield Probe('raw_byte', [i8], u64, [(-2, 2**64 - 2), (3, 3)], HERE / 'generic.vive')
    yield Probe('signed_pattern', [], i8, [(-1,)], HERE / 'generic.vive')
    yield Probe('bucket_signed', [i16], u64, [(-32768, 0), (-1, 127), (0, 128), (32767, 255)], HERE / 'generic.vive')
    yield Probe('bucket_byte', [u8], u64, [(255, 255)], HERE / 'generic.vive')
    caller = HERE / 'precisions.vive'
    yield Probe('twice32', [u64, u64], u64, [
        (0x7f800001, 0, 0x7f800001), (0x3f800000, 1, 0x40000000), (0x80000000, 2, 0x80000000)], caller)
    yield Probe('scaled32', [u64, i8], u64, [
        (0x3f800000, -128, 0x3fb99999a0000000), (0x3f800000, 0, 0x3ff0000000000000), (2**32, 1, None)], caller)
    yield Probe('scaled64', [u64, u64], u64, [
        (0x3ff0000000000000, 0, 0x3fb999999999999a), (0x7ff0000000000001, 1, 0x7ff0000000000001)], caller)
    # Going through binary64 would erase the last unit and round down at binary32.
    yield Probe('integer32', [i64], u64, [(-2**63, 0xdf000000), (2**62 + 2**38 + 1, 0x5e800001)], caller)
    yield Probe('integer64', [u64], u64, [(2**64-1, 0x43f0000000000000)], caller)
    yield Probe('temperature32', [i64], u64, [(-20, 0xc1a00000), (100, 0x42c80000)], caller)
    yield Probe('one32', [], u64, [(0x3f800000,)], HERE / 'generic.vive')
    yield Probe('one64', [], u64, [(0x3ff0000000000000,)], HERE / 'generic.vive')
    yield Probe('exponent32', [u64], u64, [(0xff800001, 255), (0x807fffff, 0), (2**32, None)], HERE / 'generic.vive')
    yield Probe('exponent64', [u64], u64, [(0xfff0000000000001, 2047), (0x3ff0000000000000, 1023)], HERE / 'generic.vive')
    yield Probe('sign32', [u64], u64, [(0x80000000, 1), (0x7f800001, 0), (2**32, None)], HERE / 'generic.vive')
    yield Probe('swapped_byte', [i8], u64, [(-112, 9), (97, 0x16)], HERE / 'generic.vive')
    yield Probe('swapped_word', [u64], u64, [(0xffff000000001233, 0x1233ffff0000)], HERE / 'generic.vive')
    yield Probe('stored_byte', [i8, u64], u64, [(-2, 0, 254), (-1, 60, 15), (3, 64, None)], HERE / 'generic.vive')
    yield Probe('stored_word', [u64, u64], u64, [(2**63, 0, 2**63), (2**63, 63, 1)], HERE / 'generic.vive')
    payload = 0x7ff8000000000003
    yield Probe('literal32', [u64], u64, [(payload, 0x3f800000)], HERE / 'generic.vive')
    yield Probe('payload64', [u64], u64, [(payload, payload)], HERE / 'generic.vive')
    yield Probe('encoded32', [u64, u64], u64, [(0x3f800000, 0, 0x3ff0000000000000), (2**32, 0, None)], HERE / 'generic.vive')
    yield Probe('encoded64', [u64, u64], u64, [(2**32, 0x7ff0000000000001, 0x7ff0000000000001)], HERE / 'generic.vive')
    yield Probe('bounded', [u8], u8, [(20, 22), (39, None)], HERE / 'generic.vive')
    yield Probe('signed', [i8], i8, [(-3, -1), (126, None)], HERE / 'generic.vive')
    yield Probe('band_edge', [u8], u8, [(20, 40), (32, 20)], HERE / 'generic.vive')
    yield Probe('signed_edge', [i64], i64, [(-2**63, 2**63 - 1), (-1, -2**63)], HERE / 'generic.vive')
    yield Probe('wide_edge', [u64], u64, [(0, 2**64 - 1), (1, 0)], HERE / 'generic.vive')
    yield Probe('first', [i16, i16], i16, [(-4, 3, -4), (3, -4, -4)], HERE / 'generic.vive')
    yield Probe('change', [i8], u8, [(-1, 0), (-2, None), (127, None)], HERE / 'generic.vive')
    yield Probe('shifted', [i8, i16], i8, [(-7, 1, -4), (0, -1, None), (1, 256, None)], HERE / 'generic.vive')
    yield Probe('half', [u8, u64], u8, [(40, 1, 20), (39, 1, None), (20, 256, None)], HERE / 'generic.vive')
    yield Probe('wrapped', [u8, u64], u8, [(253, 257, 250), (3, 2**64 - 1, 128)], HERE / 'generic.vive')
    yield Probe('bit_at', [i64], u8, [(-1, None), (7, 128), (8, None)], HERE / 'generic.vive')
    yield Probe('oversized_count', [u8], u8, [(0, None)], HERE / 'generic.vive')
    yield Probe('raw_sum', [u8], u64, [(0, 511), (255, 766)], HERE / 'generic.vive')
    yield Probe('uniform', [i8, i64], u64, [
        (-2, 0, 0), (-2, 4, 1), (-2, 31, 1), (0, 4, 1), (0, -1, None)], HERE / 'generic.vive')
    yield Probe('selected', [i64], u8, [(-3, 128), (30, 128), (31, None)], HERE / 'generic.vive')
    yield Probe('lower_bound', [u64], i64, [(1, -40), (0, -2**63)])
    yield Probe('upper_bound', [u64], u64, [(2**64 - 1, 100), (0, 2**32 - 1)])
    yield Probe('projected_bound', [u64], u64, [(9, 2**64 - 10), (0, 2**64 - 1)])
    yield Probe('truncate', [u64], u64, [(2**64 - 1, 2**32 - 1)])
    yield Probe('lookup', [u8, u16], u64, [(2, 256, 90), (3, 1, None), (0, 0, None)])
    yield Probe('slot_value', [u8, u64], u64, [(254, 1, 9), (255, 0, 9), (255, 1, None)])
    yield Probe('position', [i16], u64, [(-1, None), (0, None), (255, 255), (256, None)])
    yield Probe('signed_digest', [i32], u64, [(-1, 0xFF53525ED3BD51CD), (-2**31, 0x977C8534FBDE60F2)],
                CORE / 'bench/derived-keys/keys.vive')
    yield Probe('same_words', [u64, u64], u64, [(2**63, 2**63, 1), (2**63, 0, 0)],
                CORE / 'bench/derived-keys/keys.vive')
    yield Probe('matched', [u8, u8], u8, [(255, 255, 255), (128, 0, None), (0, 0, 0)])
    yield Probe('smaller_word', [u64, u64], u64, [(2**63, 17, 17), (7, 2**63, 7)])
    yield Probe('ranked', [i32, i32], u64, [(-4, 0, 0), (3, -2, 2), (-7, -7, 1)])


def member_values():
    yield Probe('member_step', [i16], i16, [(-8, -7), (-3, -2), (-1, 0), (-4, None), (8, 9), (32767, None)])
    yield Probe('next_step', [i64, i16], i16, [
        (-2**63, -2, -1), (0, 32767, 1), (0, -1, 1), (1, -1, None),
    ])
    yield Probe('sampled', [u64, u64], u64, [(3, 0, 34), (3, 1, 34)])
    yield Probe('byte_class', [u8], u64, [(6, 1), (7, 0), (127, 0), (128, 2), (255, 3)])
    yield Probe('signed_byte', [i8], u64, [(-1, 0), (65, 1)])
    yield Probe('compare_score', [u8, i16], u64, [(255, -1, 2), (255, 255, 1), (0, 256, 0)])
    yield Probe('above_floor', [i8, i16], u64, [(-40, -39, 1), (-1, -2, 0)])


def mixed_widths():
    yield Probe('raise_floor', [i8, i16], i16, [(-128, -129, -128), (-1, 256, 256), (127, 127, 127)])
    yield Probe('combine', [u8, i16], i16, [(0, -2, -1), (250, 1, 6), (255, -10, None), (1, 32767, None)])
    yield Probe('flagged_step', [u8], u64, [(0, 1), (254, 256), (255, None)])
    yield Probe('combine_scores', [i8, i32], i32, [(34, -10, 14), (99, 2, None), (75, 20, None)])
    yield Probe('advance_byte', [i8, u64], i16, [(127, 1, -128), (-1, 0, -1), (-1, 1, 0)])
    yield Probe('difference', [i16, i16], i16, [(8, 11, -3), (8, 6, -1), (-32768, 1, None)])
    yield Probe('shifted_mask', [u64], u64, [(42, 50), (2**64 - 9, 2**64 - 1), (2**64 - 8, None)])
    yield Probe('shift', [i32, i64], i32, [(-1, 31, -2**31), (1, 31, None), (0, -1, None), (3, 2**32, None)])
    yield Probe('magnitude', [i8], u8, [(127, 127), (-1, None)])
    yield Probe('negative', [u32], i8, [(127, 127), (128, None)])


def score_updates():
    yield Probe('below_zero', [u64], i8, [(0, None), (2**64 - 1, None)])
    yield Probe('negative_cap', [i64, i8], i64, [
        (-2**63, -128, -2**63), (0, -128, -16), (-1, -9, -9), (2**63 - 1, 127, -1),
    ])
    yield Probe('lower_bound_pair', [i16, u8], i32, [(-1234, 255, -1234), (256, 255, 255)])
    yield Probe('higher_score', [i8, i8], i8, [(-40, -1, -1), (100, -1, 100)])
    # 101 lies outside Score, so only the native wrapper receives that input.
    yield Probe('update', [i8, i8], i32, [(34, -40, -6), (100, 1, None)],
                native_only=((101, -40, None),))
    yield Probe('update_or_keep', [i8, i8], i64, [(34, -40, -6), (100, 1, 100)])
    yield Probe('same_on_overflow', [i8, i8], i8, [(125, 3, 125), (125, 2, 127)])


def products_and_quotients():
    yield Probe('wrapping', [u16, u16], u16, [(65535, 65535, 1)])
    yield Probe('unsigned', [u64, u64], u64, [(2**64 - 1, 1, 2**64 - 1), (2**63, 2, None)])
    yield Probe('quotient', [i64, i64], i64, [(-9, 2, -4), (-2**63, -1, None), (1, 0, None)])
    yield Probe('remainder', [i64, i64], i64, [(-9, 2, -1), (-2**63, -1, 0)])
    for name, width in [('signed_divmod', 64), ('signed_divmod32', 32)]:
        minimum = -2**(width-1)
        cases = [(1, (1 << width) % 2**64, 0, None)]
        for a, b, q, r in [(minimum, -1, minimum, 0), (-9, 2, -4, -1), (9, -2, -4, 1)]:
            for part, value in enumerate((q, r)):
                cases.append((a % 2**width, b % 2**width, part, value % 2**64))
        yield Probe('result_' + name, [u64, u64, u64], u64, cases)


def wide_division():
    cases = [(0, 1, 0, 0, None), (7, 0, 7, 0, None)]
    # Exercise normalization and the two-step correction of a trial digit.
    for d in [1, 3, 2**32, 0x80000000ffffffff, 2**64 - 1]:
        for lo in (0, 2**64 - 1):
            hi = d - 1
            for part, value in enumerate(divmod((hi << 64) + lo, d)):
                cases.append((hi, lo, d, part, value))
    yield Probe('result_wide_divmod', [u64]*4, u64, cases)


def random_words():
    yield Probe('splitmix64_mix', [u64], u64, [
        (0, 0), (0x9e3779b97f4a7c15, 0xe220a8397b1dcdaf),
        (2**64 - 1, 0xb4d055fcf2cbbd7b), (0x0123456789abcdef, 0xb2c058e4ebb5112c),
    ], CORE / 'std/splitmix64.vive')
    # Random123 v1.14.0 tests/kat_vectors, philox4x32 10.
    yield Probe('philox_matches', [u64]*7, u64, [
        (0, 0, 0,
         0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8, 1),
        (2**64 - 1, 2**64 - 1, 2**64 - 1,
         0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd, 1),
        (0x85a308d3243f6a88, 0x0370734413198a2e, 0x299f31d0a4093822,
         0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1, 1),
    ])
    limit = 2**64 - 1
    yield Probe('philox_sample', [u64]*7, u64, [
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


def long_dispatch(source):
    # Exercise both a long path to a single write and a long chain of misses.
    n = 32_768
    tests = ''.join(f't{i}:\n  eq key {i} -> arm{i % 2} t{i + 1}\n' for i in range(1, n))
    jumps = ''.join(f'j{i}:\n  jump j{i + 1}\n' for i in range(2 * n))
    source.write_text('pub proc grouped in key:word x?:word ok = x err =\n'
                      f'  eq key 0 -> j0 t1\n{tests}t{n}:\n  return err\n{jumps}j{2 * n}:\n  jump arm0\n'
                      'arm0:\n  set x 7\n  return ok\narm1:\n  set x 2\n  return ok\nend\n')
    return Probe('grouped', [u64], u64, [(0, 7), (n - 2, 7), (n - 1, 2), (n, None)], source)


def probes():
    for group in (residue_windows, bitmap_scalars, integer_bounds, member_values, mixed_widths,
                  score_updates, products_and_quotients, wide_division, random_words):
        yield from group()
    for carrier, size in (('word', 64), ('u32', 32), ('u16', 16), ('u8', 8)):
        yield from strided_fields(carrier, size)
    for name, lanes in (('lanes32', 4), ('lanes', 8)):
        yield from byte_lanes(name, lanes)


if __name__ == '__main__':
    with TemporaryDirectory() as work:
        check_probes(SOURCE, [*probes(), long_dispatch(Path(work) / 'dispatch.vive')])
