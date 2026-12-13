"""Check floating point flags and rounding, table extents and overlapping loans."""
import ctypes as ct
import struct

from runner import HERE, Frame, map_fixture, run


def channel_frames():
    lanes = [(0x80000000, 0, 0), (0x40000000, 0x3f800000, 129), (0x3f000000, 0x3f800000, 127)] * 16
    lanes[17] = (0x7f800001, 0, 255)
    lanes[34] = (0, 0xff7fffff, 255)
    a, b, exponents = zip(*lanes)
    reads = tuple(struct.pack(f"<{len(lanes)}I", *xs) for xs in (a, b))
    expected = struct.pack(f"<{len(lanes)}f", *exponents)
    yield Frame("pair_exponents", reads, bytes(len(expected)), (len(lanes),), True, expected)

    for n in (0, 1, 17, 32, 33):
        values = list(range(1, n + 1))
        yield Frame("previous_cell", (bytes(values),), bytes(n), (n,), True, bytes(range(n)), n)
        src = struct.pack(f"<{n + 1}f", *range(n + 1))
        out = struct.pack(f"<{n}f", *(2.5*i + 0.5 for i in range(n)))
        yield Frame("paired_taps", (src,), bytes(n * 4), (n,), True, out)
        if n:
            yield Frame("paired_taps", (src[:-1],), bytes(n * 4), (n,), False, out[:-4] + bytes(4))

    for n in (17, 32, 33):
        src = b"!" + b"".join(struct.pack("<f", i) + struct.pack(">f", n - i) for i in range(n))
        out = struct.pack(f"<{n}f", *(2*i - n for i in range(n)))
        yield Frame("channel_difference", (src,), bytes(n * 4), (n,), True, out)
        yield Frame("channel_difference", (src[:-1],), bytes(n * 4), (n,), False, out[:-4] + bytes(4))

    src = b"".join(struct.pack("<8d", i, 3, 5, i + 1, 7, 11, 13, i + 2) for i in range(19))
    out = struct.pack("<19d", *(-98 - 5*i for i in range(19)))
    yield Frame("channel_dot_difference", (src,), bytes(len(out)), (19,), True, out)
    yield Frame("channel_dot_difference", (src[:-1],), bytes(len(out)), (19,), False, out[:-8] + bytes(8))

    yield Frame("finite_words", (b"\xff" * 64,), bytes(17), (17,), False, b"\x01" * 16 + b"\x00")


def lookup_frames():
    codes = bytes([0x81] * 17 + list(range(16)))
    table = b"".join(struct.pack(">ff", -1, i + 0.5) for i in range(16))
    initial = b"!" * (len(codes) * 4)
    expected = b"".join(struct.pack("<f", 2 * (code & 15) + 1) for code in codes)
    yield Frame("lookup_scale", (codes, table), initial, (), True, expected)
    # A short table still commits all iterations before the first missing field.
    yield Frame("lookup_scale", (codes, table[:-1]), initial, (), False, expected[:-4] + b"!!!!")
    pair = struct.pack("<ff", 0, 2**64)
    bits = b"".join(struct.pack("<f", code & 1) for code in codes)
    yield Frame("lookup_pair", (codes, pair), initial, (0,), True, bits)
    squares = b"".join(struct.pack("<f", float("inf") if code & 1 else 0) for code in codes)
    yield Frame("lookup_pair", (codes, pair), initial, (1,), True, squares)
    yield Frame("lookup_pair", (codes, pair), initial[:-1], (1,), False, squares[:-4] + initial[-4:-1])

    # The last sum needs 33 or 65 bits. Only the wider inputs can overflow.
    for size in (4, 8):
        src = bytes(17 * size) + b"\xff" * size
        rhs = (1).to_bytes(size, "little") * 18
        last = struct.pack("<Q", 1 << 32) if size == 4 else b"!" * 8
        yield Frame(f"sum_u{size * 8}le", (src, rhs), b"!" * (18 * 8), (), size == 4,
                    struct.pack("<Q", 1) * 17 + last)

    keys = bytes(range(32)) + bytes([255])
    cells = bytes(range(256)) * 4
    selected = b"".join(cells[4 * k:4 * k + 4] for k in keys)
    yield Frame("lookup_cells", (keys, cells), initial, (), True, selected)
    yield Frame("lookup_cells", (keys, cells[:-1]), initial, (), False, selected[:-4] + b"!!!!")
    yield Frame("lookup_cells", (keys, cells), initial[:-1], (), False, selected[:-4] + b"!!!")

    yield Frame("lookup_after", (keys, cells), b"!!!!" + initial, (0,), True, b"!!!!" + selected)
    # The first product fits and the wrapping addition selects byte zero.
    # The next product overflows, so only the first cell is written.
    yield Frame("lookup_after", (keys, cells), initial, (2**62 - 1,), False, selected[:4] + initial[4:])


def effect_frames():
    # A scalar read can refuse between rows after full groups have committed.
    keys = struct.pack("<III", 0, 0x80000000, 31)
    for width, size in ((3, 12), (16, 12), (16, 11), (17, 12), (47, 12)):
        dst = (struct.pack("<IIII", 0, 31, 0x1000001, 0xffffffff) * width)[:12*width]
        data = bytearray(dst)
        for i in range((size//4)*width):
            key = struct.unpack_from("<I", keys, 4*(i//width))[0]
            raw = struct.unpack_from("<I", dst, 4*i)[0]
            bits = struct.unpack("<I", struct.pack("<f", raw))[0]
            struct.pack_into("<I", data, 4*i, bits ^ key)
        yield Frame("converted_rows", (keys[:size],), dst, (3, width, 4*width), size == 12, bytes(data))

    # Rounding sqrt(6) before the reciprocal would change the final bit.
    for length in (33, 19):
        src = struct.pack("<f", 6) * length
        after = struct.pack("<I", 0x3ed105ec) * length + bytes(4 * (33 - length))
        yield Frame("wide_root", (src,), bytes(132), (33,), length == 33, after)
    for raw, root in ((1 << 63, 0), (1, 0), (0xbff0000000000000, 0x3ff6a09e667f3bcd),
                      (0xfff0000000000000, 0x7ff0000000000000)):
        yield Frame("magnitude", (), bytes(8), (raw,), True, root.to_bytes(8, "little"))

    dst = bytes([173]) * 33
    source = bytes([3]) * 17 + bytes((0, 2, 6)) + bytes([3]) * 13
    yield Frame("exponent_map", (source,), dst, (0, 0xc0000000), True,
                bytes([127]) * 17 + bytes((255, 0, 128)) + bytes([127]) * 13)
    for origin, byte, exponent in ((2**32-1, 1, 143), (2**64-1, 0, 159)):
        yield Frame("exponent_map", (bytes([byte]) * 33,), dst, (origin, 0), True, bytes([exponent]) * 33)
    yield Frame("carried_fenv", (bytes([1]) * 33,), dst, (), True, bytes([1]) * 33)

    src = bytes((3, 252)) * 17
    # Both branches feed sqrt(1). The rejected marker is only tested in the low branch.
    yield Frame("sample_map", (src,), dst, (33, 252, 0xc0000000), True, bytes([127]) * 33)
    for first in (0, 1, 15, 16, 17, 32):
        src = bytes([3]) * first + bytes(33 - first)
        yield Frame("sample_map", (src,), dst, (33, 0, 0xc0000000),
                    False, bytes([127]) * first + dst[first:])


def check_typed_tables(image):
    keys = bytes([*range(31), 255])
    word = ct.c_uint32
    initial = bytes([173]) * (4 * len(keys))
    table = (word * 256)(*(i * 0x01010101 for i in range(256)))
    view = [ct.c_void_p, ct.c_size_t]
    for sliced, call in [(False, image.vive_test_lookup_fixed), (True, image.vive_test_lookup_slice)]:
        call.argtypes = [*view, *(view if sliced else [ct.c_void_p]), *view]
        call.restype = ct.c_bool
        for count in ([17, 255, 256] if sliced else [256]):
            args = (table, count) if sliced else (table,)
            for size in (len(initial) - 5, len(initial)):
                dst = ct.create_string_buffer(initial, len(initial))
                ok = call(keys, len(keys), *args, dst, size)
                prefix = bytearray()
                for key in keys:
                    if key >= count or len(prefix) + 4 > size:
                        break
                    prefix.extend(bytes([key]) * 4)
                assert ok == (len(prefix) == len(initial))
                assert dst.raw == prefix + initial[len(prefix):]
            before = bytes(table)
            assert not call(keys, len(keys), *args, ct.byref(table, 4), len(initial))
            assert bytes(table) == before

    # An unused lookup can still refuse before the next floating-point store.
    repeat = image.vive_test_check_table_repeat
    repeat.argtypes = [*view, *view, ct.c_uint64]
    repeat.restype = ct.c_bool
    dst = ct.create_string_buffer(struct.pack("<16f", *([1.0] * 16)), 64)
    assert not repeat(table, 3, dst, 64, 2)
    assert struct.unpack("<16f", dst.raw) == (2.0,) * 3 + (1.0,) * 13


def check_effects(image):
    check_typed_tables(image)
    # A destination inside a complete table would change later lookups.
    table = ct.create_string_buffer(bytes(range(128)))
    before = table.raw
    assert not image.vive_test_lookup_scale(bytes(16), 16, table, 128, ct.byref(table, 4), 64)
    assert table.raw == before

    for probe, message in (
        (image.refused_tap_sets_overflow, "first tap lost overflow before a short second read"),
        (image.converted_row_flags, "inexact flags differ on completed and refused rows"),
        (image.lookup_pair_flags, "table results lost arithmetic flags before masking"),
        (image.refusal_preserves_fp_state, "FP state changed after a refused lane"),
        (image.committed_domain_matches_libm, "committed sqrt domain state differs from scalar libm"),
        (image.wide_root_flags, "mixed precision changed a committed or refused FP effect"),
        (image.domain_root_flags, "sqrt of a sum of squares lost rounding or sticky flags"),
        (image.carried_sqrt_sets_invalid, "lost the FP effect of a dropped loop-carried sqrt"),
    ):
        probe.restype = ct.c_bool
        assert probe(), message


def fixture(_work):
    return map_fixture([*channel_frames(), *lookup_frames(), *effect_frames()],
                       extra_workers=("lookup_fixed", "lookup_slice", "check_table_repeat", "signed_root"),
                       extra_sources=(HERE / "float_state.c",), probe=check_effects)


if __name__ == "__main__":
    run(fixture)
