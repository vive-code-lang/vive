"""Check directed rounding, saturation and overlapping native integer rows."""
import ctypes as C
import struct

from native import row_libraries, run, word_op


def check(work):
    word = C.c_uint64
    view = [C.c_void_p, C.c_size_t]
    for variant, lib in row_libraries(work, 'native/int32_rows.vive', 'int32_rows.vive', foreign=True):
        rows = lib.vive_convert_int32_rows
        rows.argtypes, rows.restype = view * 2 + [word] * 7, C.c_bool
        pack = lib.vive_convert_int32_inplace
        pack.argtypes, pack.restype = view + [word] * 3, C.c_bool
        load, store = word(), word()
        assert word_op(lib, 'int32_read_map', 2)(1, 1, C.byref(load))
        assert word_op(lib, 'int32_write_map', 3)(1, 0, 1, C.byref(store))
        # This qword sits one bit above a binary32 midpoint. The two signs
        # round in opposite directions for the directed modes.
        x = (1 << 54) + (1 << 30) + 1
        src = struct.pack('<qq', -x, x)
        dst = C.create_string_buffer(2 * 17 * 4)
        for direction, (up, down) in enumerate(((1, 1), (0, 0), (1, 0), (0, 1), (1, 1))):
            args = (2, 17, -8, 0, 64, load.value, direction)
            before = dst.raw
            assert not rows(dst, len(dst), src, len(src)-1, *args) and dst.raw == before
            success = rows(dst, len(dst), src, len(src), *args)
            if variant == 'checked' and direction == 4:
                assert not success and dst.raw == before
            else:
                assert success
                assert dst.raw == struct.pack('<I', 0x5a800000 + up)*17 + struct.pack('<I', 0xda800000 + down)*17

        if variant != 'checked':
            # An odd packed row crosses the vector boundary. The final
            # negative NaN saturates high, just like the initial one.
            words = struct.pack('<7I', 0xffc00001, 0x7f800000, 0xff800000,
                                0x4f800000, 0x40200000, 0xc0200000, 0xffc00001)
            for policy, hi, lo, neg in ((4, 0xffffffff, 0, 0), (5, 0x7fffffff, 0x80000000, 0xfffffffd)):
                expected = struct.pack('<7I', hi, hi, lo, hi, 2, neg, hi)
                buf = C.create_string_buffer(words, len(words))
                args = (1, 7, 28, 4, 32, policy, 4)
                assert not rows(buf, len(buf), words, len(words)-1, *args) and buf.raw == words
                lib.seed_round()
                ok = rows(buf, len(buf), words, len(words), *args)
                assert lib.retained_flags() and ok and buf.raw == expected
                buf.raw = words
                lib.seed_round()
                ok = pack(buf, len(buf), 32, policy, 4)
                assert lib.retained_flags() and ok and buf.raw == expected

        src = struct.pack('<4I', 0xff800001, 0xff800000, 0x40200000, 0xc0600000) * 9
        for direction in (0, 4) if variant != 'checked' else (0,):
            expected = bytes((127, 128, 2, 252)) * 9
            for policy in (5, 11):
                buf = C.create_string_buffer(src, len(src))
                assert not pack(buf, len(buf)-1, 8, policy, direction) and buf.raw == src
                assert pack(buf, len(buf), 8, policy, direction)
                assert buf.raw == expected + src[len(expected):]

            wide = C.create_string_buffer(36 * 8)
            assert rows(wide, len(wide), src, len(src), 4, 9, 36, 4, 64, 11, direction)
            assert wide.raw == struct.pack('<4q', (1 << 63) - 1, -(1 << 63), 2, -4)*9

            # A direct strided store rounds before saturating a 64-bit cell.
            assert rows(wide, len(wide), src, len(src), 2, 18, 0, 8, 64, store.value, direction)
            assert wide.raw == struct.pack('<2q', (1 << 63) - 1, 2) * 18

            ints = struct.pack('<3i', -(1 << 31), 7, (1 << 31)-1) * 12
            assert rows(wide, len(wide), ints, len(ints), 1, 36, 0, 4, 64, 8, direction)
            assert wide.raw == struct.pack('<3Q', 0, 7, (1 << 31)-1) * 12

            # Changing the signedness of 0x80000000 clamps it to an endpoint.
            for policy, low in ((6, 0x80000000), (7, 0x7fffffff), (8, 0), (9, 0x80000000)):
                buf = C.create_string_buffer(ints, len(ints))
                assert pack(buf, len(buf), 32, policy, direction)
                assert buf.raw == struct.pack('<3I', low, 7, 0x7fffffff) * 12

        if variant != 'checked':
            alias = lib.vive_native_int32_load_inplace
            alias.argtypes, alias.restype = view + [word]*4, C.c_bool
            raw = bytes(range(68))
            buf = C.create_string_buffer(raw, len(raw))
            assert not alias(buf, len(buf)-1, 17, 1, 8, 0) and buf.raw == raw
            if alias(buf, len(buf), 17, 1, 8, 0):
                # Byte 16 holds the fifth expanded cell after the first group.
                assert buf.raw == struct.pack('<17I', *range(16), 4)
            else:
                assert buf.raw == raw
            # A zero stride reads cell zero again after each in-place store.
            raw = struct.pack('<I', 1) + bytes(32*4)
            buf = C.create_string_buffer(raw, len(raw))
            if alias(buf, len(buf), 33, 0, 32, 2):
                assert buf.raw == struct.pack('<f', 1)*16 + struct.pack('<f', 0x3f800000)*17
            else:
                assert buf.raw == raw


if __name__ == '__main__':
    run(check)
