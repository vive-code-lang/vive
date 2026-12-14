"""Compare typed reads and writes with byte-level Reference observations."""
import ctypes as c
from functools import partial
import os
import struct
import subprocess
import sys
import tempfile

from check import CORE, SOURCE, VIVE

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.native_workers import load_workers
from core.tests.integration.reference_cases import Call, check_calls

ptr, size_t, word, short = c.c_void_p, c.c_size_t, c.c_uint64, c.c_int16


def byte_probe(dll, calls, name, result_type, *inputs):
    native = getattr(dll, 'vive_' + name)
    native.argtypes = [ptr, size_t, *inputs, c.POINTER(result_type)]
    native.restype = c.c_bool

    def compare(data, args, result, updated, *, fault=False):
        backing = c.create_string_buffer(data, len(data))
        out = result_type(71)
        ok = native(backing, len(data), *args, c.byref(out))
        assert (ok, out.value, bytes(backing)) == (
            result is not None, 71 if result is None else result, updated), (name, args)
        arguments = ('hex:' + data.hex(), *args)
        if fault:
            observed = subprocess.run([VIVE, 'opt', 'inspect', SOURCE, name,
                '--emit', 'reference', '--', *map(str, arguments)], capture_output=True)
            assert observed.returncode == 1 and b'fault in procedure' in observed.stderr
        else:
            calls.append(Call(name, arguments, result, updated))

    return compare


def inline_arrays(dll, probe):
    edit = probe('packet_edit', word, word, word)
    before = bytes(range(16))
    envelope = before + bytes([1, 0xBA, 0xDB, 0xED])
    malformed = before + bytes([2, 0xBA, 0xDB, 0xED])
    paint = probe('fork_fields', word, word, word)
    body = before[:4] + struct.pack('=I', 73) + before[8:]
    paint(envelope, (0, 0), 1, body[:13] + bytes([91]) + envelope[14:])
    paint(envelope + malformed, (0, 1), None, envelope + malformed)
    relay = probe('relay_fields', word, word, word)
    data = envelope[:8] + struct.pack('=I', 73) + envelope[12:]
    tags = envelope[:13] + bytes([91]) + envelope[14:]
    relay(envelope * 4, (1, 1), 2, envelope * 2 + data + tags)
    relay(envelope + malformed, (0, 0), None, envelope + malformed)
    sides = probe('fork_sides', word, word)
    painted = body + envelope[16:]
    sides(envelope * 3, (2,), 3, painted + envelope + painted)
    sides(envelope * 3, (3,), None, envelope * 3)
    sides(envelope + malformed, (1,), None, envelope + malformed)
    edges = probe('fork_edges', word)
    cells = struct.pack('=5I', 1, 2, 3, 4, 5)
    edges(cells[:8], (), None, cells[:8])
    edges(cells[:16], (), None, struct.pack('=4I', 1, 73, 3, 4))
    edges(cells, (), 1, struct.pack('=5I', 1, 73, 3, 4, 73))

    middle = probe('fork_middle', word, word, word, word)
    middle(cells, (1, 3, 2), 2, struct.pack('=5I', 1, 2, 73, 4, 73))
    middle(cells, (1, 3, 3), None, cells)
    middle(cells, (2, 3, 2), None, struct.pack('=5I', 1, 2, 3, 4, 73))

    write = probe('edit_fields', word, word, word)
    left = struct.pack('=I', 11) + envelope[4:]
    right = envelope[:12] + bytes([22]) + envelope[13:]
    write(envelope * 2, (1, 0), 12, right + left)
    write(envelope + malformed, (1, 0), 1, envelope + malformed)
    write(envelope + malformed, (0, 1), 2, envelope + malformed)
    windows = probe('field_windows', word, word, word)
    initial = before * 2
    # Both the array view and the original tags overlap the destination.
    shift = probe('shift_packet', word, word)
    shift(initial, (8,), struct.unpack('=I', before[:4])[0],
          before[:8] + before[4:] + before[12:] + initial[24:])
    changed = before + struct.pack('=II', 81, 8)
    tail = bytes([7, 7]) + before[14:]
    windows(initial, (1, 2), 93, changed + struct.pack('=I', 93) + tail)
    windows(initial, (2, 0), None, initial)
    windows(initial, (1, 3), None, changed + before[8:12] + tail)
    windows(initial, (1, 1), None, changed + before[8:12] + tail, fault=True)
    width = probe('cut_width', word, word, word, word)
    raw = bytes([254, 255])
    for args, result in [((1, 1, 0), 256), ((0, 2, 0), 510), ((1, 2, 0), 0), ((1, 1, 1), 1)]:
        width(raw, args, result, raw)
    update = probe('cut_update', word, word, word, word)
    update(raw, (1, 1, 0), 12, bytes([254, 0]))
    update(raw, (1, 2, 0), 0, raw)
    update(raw, (1, 1, 1), 1, raw)
    store = probe('cut_store', word, word, word)
    typed = initial[:20] + struct.pack('=I', 42) + initial[24:]
    store(initial, (0, 0), 1, typed[:29] + bytes([14]) + typed[30:])
    store(initial, (0, 1), None, typed)
    ordered = probe('window_method', word, word, word, word)
    packet_id = struct.pack('=H', struct.unpack('=H', initial[30:])[0] + 513)
    ordered(initial, (0, 0, 513), 12 + 0x0d0d, initial[:28] + bytes([13, 13]) + packet_id)
    ordered(initial, (0, 1, 513), 12 + 0x0c0e, initial[:28] + bytes([12, 14]) + packet_id)
    ordered(initial, (0, 0, 65535), None, initial)
    ordered(initial, (0, 0, 65536), None, initial)
    zero = initial[:30] + bytes(2)
    ordered(zero, (0, 1, 0x4000), 13 + 0x0c0e, zero[:28] + bytes([12, 14]) + struct.pack('=H', 0x4000))
    ordered(zero, (0, 1, 0x8000), None, zero[:30] + struct.pack('=H', 0x8000))
    full = initial[:28] + bytes([255, 255]) + initial[30:]
    ordered(full, (0, 1, 513), None, full[:30] + packet_id)
    ordered(initial, (1, 0, 513), None, initial)
    fields = probe('window_fields', word, word, word, word)
    fields(initial, (1, 2, 0), 1, initial[:20] + struct.pack('=I', 93) + initial[24:])
    fields(initial, (1, 2, 1), None, initial)
    fields(initial, (1, 3, 0), None, initial)
    suffix = probe('field_suffix', word, word, word)
    changed = before[:4] + struct.pack('=I', 93) + before[8:13] + bytes([7]) + before[14:]
    suffix(initial, (0, 1), struct.unpack('=I', before[4:8])[0], changed + before)
    source = before[:8] + struct.pack('=I', 17) + before[12:]
    suffix(source + before, (1, 2), 17, source + changed)
    for args in [(2, 0), (1, 3), (1, 4)]:
        suffix(initial, args, None, initial)
    choice = probe('field_choice', word, word, word)
    cell = struct.pack('=I', 81)
    changed = before[:4] + cell + before[8:12] + bytes([7]) + before[13:]
    choice(initial, (0, 2**64 - 1), struct.unpack('=I', before[4:8])[0], changed + before)
    changed = before[:8] + cell + before[12:13] + bytes([7]) + before[14:]
    choice(before + source, (1, 2), 17, before + changed)
    choice(initial, (1, 3), None, initial)
    snapshot = probe('field_snapshot', word, word, word)
    snapshot(initial, (1, 1), None, initial, fault=True)
    split = probe('mark_split', word, word)
    mark = struct.pack('=I', 0x87654321)
    split(initial, (0,), 0x87654321, mark + initial[4:28] + bytes([9]) + initial[29:])
    split(initial, (2,), None, initial[:8] + mark + initial[12:])
    window = probe('byte_windows', word, word, word)
    window(b'', (0, 0), 0, b'')
    data = bytes(range(32))
    window(data, (1, 1), 32, bytes([5]) + data[1:-1] + bytes([19]))
    window(data, (2, 0), 32, bytes([5]) + data[1:])
    window(data, (1, 2**64 - 1), None, data)
    fork = probe('fork_regions', word, word)
    fork(data, (13,), 5, data[:4] + struct.pack('=I', 73) + data[8:14] + bytes([91]) + data[15:])
    fork(data, (11,), None, data)
    fork(data, (31,), None, data)
    regions = probe('mark_regions', *[word] * 4)
    regions(data, (3, 16, 2), 5, data[:8] + struct.pack('=I', 17) + data[12:16] +
            struct.pack('=Q', 42) + data[24:])
    regions(b'', (0, 0, 0), 0, b'')
    for args in ((5, 16, 2), (1, 4, 1), (1, 16, 2**64 - 1), (1, 33, 0)):
        regions(data, args, None, data)
    mirror = probe('mirror_cut', word, word)
    mirror(data, (3,), 5, data[:12] + data[8:12] + data[16:])
    mirror(data, (8,), 0, data)
    mirror(data, (2**64 - 1,), None, data)
    payload = probe('mark_payload', word, word)
    payload(data, (8,), 8, bytes([23]) + data[1:8] + struct.pack('=I', 7) +
            data[12:16] + struct.pack('=Q', 5) + data[24:])
    payload(data, (24,), None, data)
    payload(data, (2**64 - 1,), None, data)
    spread = probe('spread_rows', word, word, word)
    spread(data, (4, 6), 12, data[:16] + data[:4] + data[20:22] + data[4:8] + data[26:28] + data[8:12])
    for pitch in (3, 7, 2**64 - 1):
        spread(data, (4, pitch), None, data)
    spread(b'', (0, 9), 0, b'')
    # Expanded field writes need a multiword effect mask.
    class Columns(c.Structure):
        _fields_ = [('data', c.c_uint32 * 3)]

    columns = Columns((31, 123, 4095))
    rows = (c.c_uint32 * 32).from_buffer_copy(before * 8)
    broadcast = dll.vive_broadcast
    broadcast.argtypes, broadcast.restype = [Columns, ptr, size_t], c.c_bool
    assert broadcast(columns, rows, 8)
    assert bytes(rows) == (bytes(columns) + before[12:]) * 8

    for index, size in ((0, 0), (1, 1), (0, 2), (1, 3), (2, 2), (3, 0), (2**64 - 1, 2)):
        after = bytearray(before)
        if index < 3:
            struct.pack_into('<I', after, 4 * index, 0x87654321)
        if index < 2:
            after[12 + index] = 9
        ok = index < 2 and size <= 2
        if ok:
            after[12:12+size] = bytes([7]) * size
        edit(before, (index, size), int(ok), bytes(after))

    adjacent = probe('adjacent', word, word)
    adjacent(before, (2,), 3, before[:2] + before[:1] + before[3:])
    adjacent(before, (16,), None, before)

    append = probe('append_reading', word, word)
    append(before, (1,), 2, before[:3] + b'def' + before[6:])
    append(before, (2,), None, before)

    bump = probe('bump_reading', word)
    bump(before, (), 2, before[:8] + bytes([9]) + before[9:])
    bump(before[:8], (), None, before[:8])

    mark = probe('mark_readings', word, word)
    mark(b'abcde', (0,), 3, b'ab\xffde')
    mark(b'abcde', (1,), 5, b'abcd\xff')
    mark(b'ab', (0,), 0, b'ab')


def readings(probe):
    data = bytes(range(1, 8))
    total = probe('readings_total', word)
    total(data, (), 0x010203 + 0x040506 + 0x0201 + 0x0403 + 0x0605 + 7, data)
    total(b'\x08\x09', (), 8 + 9 + 0x0908, b'\x08\x09')
    replace_field = probe('replace_reading', *[word] * 5)
    replace_field(data, (1, 1, 0, 0xABCDEF), 0x040506, bytes.fromhex('010203abcdef07'))
    for args in ((2, 1, 0, 0), (1, 1, 2**64 // 3 + 1, 0), (0, 1, 0, 1 << 24)):
        replace_field(data, args, None, data)
    nan = struct.pack('<I', 0x7F800001)
    copy_float = probe('copy_float', word, word)
    copy_float(bytes(4) + nan, (1,), 0x7F800001, nan * 2)
    copy_float(bytes(4) + nan, (2**62 + 1,), None, bytes(4) + nan)
    copy = probe('copy_cell', short, word)
    cells = struct.pack('=2h', 17, -8)
    copy(cells, (1,), -8, struct.pack('=2h', -8, -8))
    copy(cells, (2,), None, cells)
    advance = probe('advance_row', c.c_int32)
    advance(struct.pack('=2i', 0, 19), (), 19, struct.pack('=2i', 1, 0))
    advance(struct.pack('=2i', 1, 19), (), None, struct.pack('=2i', 2, 19))
    marker = probe('has_marker', word)
    for data, expected in ((b'X\0y', 1), (b'Xz', 0), (b'X', None)):
        marker(data, (), expected, data)
    suffix = probe('is_suffix', word)
    for data, expected in ((b'.\0', 1), (b'!\0', 0), (b'', 1), (b'abcde', None)):
        suffix(data, (), expected, data)
    label = probe('label_mask', word)
    for data, expected in ((b'A\0B', 19), (b'A\0C', 8), (b'', 20), (b'A', 16)):
        label(data, (), expected, data)
    match = probe('same_samples', word, word, word, word)
    data = struct.pack('=4h', -255, -255, -255, 1)
    for args, expected in (((0, 4, 0), 1), ((2, 1, 2), 1), ((2, 1, 3), 0), ((3, 1, 3), 0)):
        match(data, args, expected, data)


def scalar_reads(dll, calls):
    for name, cases in (('read_pair', ((1, 31), (2, 17))),
                        ('lookup_pair', ((0, 11), (1, 17), (2, 31), (3, 37), (4, 0))),
                        ('latest', ((0, 17), (1, 0), (2, 31))),
                        ('split_pairs', ((0, 0), (1, 107), (2, 7), (3, 0))),
                        ('edit_pairs', ((0, 17), (1, 22), (2, 10)))):
        read = getattr(dll, 'vive_' + name)
        read.argtypes, read.restype = [word, c.POINTER(word)], c.c_bool
        for i, expected in cases:
            out = word()
            assert read(i, c.byref(out)) and out.value == expected
            calls.append(Call(name, (i,), expected))


def ordered_rows(probe):
    sort = probe('order_rows', word, word)
    records = [(2**32 - 1, 0, 7)] + [(1, n, n) for n in reversed(range(13))]
    def encoded(rows):
        return b''.join(struct.pack('<IIQ', *row) for row in rows)
    for rows in (records, sorted(records * 2, reverse=True), records * 3):
        sort(encoded(rows), (len(rows),), len(rows), encoded(sorted(rows)))
    bad = (0, 0, 8000000001)
    sort(encoded(records[:2] + [bad]), (3,), None, encoded(records[1::-1] + [bad]))
    # The leading key spends the restricted layout's repair allowance.
    # The following partition sees the malformed endpoint before writing.
    rows = [records[0]] + [(1, i, i) for i in range(16)] + [bad]
    after = rows[1:9] + rows[:1] + rows[9:]
    sort(encoded(rows), (len(rows),), None, encoded(after))
    middle = probe('middle_key', word, word, word, word)
    data = encoded([(2, 1, 0), (2, 1, 1), (2, 3, 2)])
    middle(data, (0, 1, 2), 1, data)
    middle(data, (2, 1, 0), 0, data)
    middle(data, (0, 1, 3), None, data)
    ties = probe('order_ties', word, word, word, word)
    rows = [(key, 0, i) for i, key in enumerate((3, 1, 1, 2, 1, 0))]
    data = encoded(rows)
    ties(data, (6, 1, 5), 6, encoded([rows[i] for i in (0, 2, 4, 1, 3, 5)]))
    ties(data, (6, 6, 6), 6, data)
    for first, end in ((4, 2), (1, 7)):
        ties(data, (6, first, end), None, data)


def record_fields(dll, probe):
    replace = probe('replace', short, word, word, short)
    row = bytes.fromhex('00 ab 01 00 02 00 fe ff')
    updated = bytes.fromhex('01 ab fd ff fd ff fd ff')
    for data, offset, count, value, success in [
        (row, 0, 1, -3, True), (row, 0, 1, -1001, False), (row * 2, 1, 1, -3, False),
        (row, 0, 2**64-1, -3, False), (row, 0, 0, -3, False),
        (bytes([2])+row[1:], 0, 1, -3, False), (row[:2]+b'\xff\x7f'+row[4:], 0, 1, -3, False),
    ]:
        replace(data, (offset, count, value), -2 if success else None, updated if success else data)

    visit_sample = probe('visit_sample', word, word, word)
    changed = bytes([1]) + row[1:]
    bad = bytes([2]) + row[1:]
    for data, index, mode, result, expected in [
        (row, 0, 0, 1, changed), (row, 0, 1, 3, changed), (row, 0, 2, None, row),
        (row, 1, 0, 2, row), (bad, 0, 0, 2, bad),
    ]:
        visit_sample(data, (index, mode), result, expected, fault=(mode == 2))

    copy_history = probe('copy_history', short, word)
    first = row + bytes(8)
    for last, index, expected in (
        (row, 1, row[:4] + row[6:] * 2),
        (row, 2, None),
        (bytes([2]) + row[1:], 1, None),
        (row[:2] + b'\xff\x7f' + row[4:], 1, None),
    ):
        data = first + last + bytes(8)
        changed = data if expected is None else first + expected + bytes(8)
        copy_history(data, (index,), None if expected is None else -2, changed)

    swap = probe('swap_pairs', word, word, word)
    table = struct.pack('=4I', 1, 2, 3, 4)
    swap(table * 2, (1, 1), 2, table + struct.pack('=4I', 2, 1, 4, 3))
    swap(table, (1, 1), None, table)

    field_edit = probe('field_edit', word, word)
    entry = row + bytes(8)
    other = b'\x01' + entry[1:]
    edited = b'\x01' + row[1:] + (42).to_bytes(8, 'little')
    invalid = entry[:2] + b'\xff\x7f' + entry[4:]
    marked = row + (7).to_bytes(8, 'little')
    advance = probe('advance_stamp', word, word, word)
    advance(entry + marked, (1, 2), 9, entry + row + (9).to_bytes(8, 'little'))
    advance(marked, (0, 2**64 - 1), None, marked)
    copy = probe('copy_entry', word, word)
    copy(entry + marked + other, (1,), 3, entry + entry + other)
    copy(entry + marked, (1,), 12, entry + entry)
    shift = probe('shift_entries', word, word)
    src = entry + marked + entry + other
    shift(src, (2,), 4, marked + marked + other + other)
    shift(src, (5,), None, src)
    shift(src, (0,), None, marked + marked + entry + other)
    padded = entry[:1] + b'\xcd' + entry[2:]
    shift(entry + invalid + padded + other, (2,), None, entry + invalid + other[:1] + padded[1:] + other)
    save = probe('save_history', word, word, word)
    saved = entry[:6] + entry[4:6] + entry[8:]
    save(entry * 2, (1, 1), 2, saved * 2)
    save(invalid + entry, (1, 1), None, invalid + saved)
    save(entry * 2, (1, 2), None, entry + saved)
    for first, index, result, expected in [
        (entry, 0, 1, edited + other), (entry, 1, 2, entry + edited),
        (invalid, 0, None, invalid + other), (entry, 2, None, entry + other),
        (marked, 0, None, b'\x01' + marked[1:] + other),
    ]:
        field_edit(first + other, (index,), result, expected)

    fn = dll.vive_update_batch
    fn.argtypes, fn.restype = [ptr, word, c.POINTER(word)], c.c_bool
    batch = (word * 4).from_buffer_copy(marked + other)
    previous = word(19)
    assert not fn(batch, 2, c.byref(previous)) and previous.value == 19
    assert bytes(batch) == marked + other
    assert fn(batch, 0, c.byref(previous)) and previous.value == 7
    assert batch[1] == 8 and bytes(batch)[0] == 1 and bytes(batch)[16:] == other

    read = probe('history_read', word, word, word)
    for args, result in (((0, 1), 4), ((0, 2), 2), ((1, 0), 1)):
        read(entry * 2, args, result, entry * 2)
    read(entry + invalid, (0, 0), 1, entry + invalid)

    nested_edit = probe('nested_edit', word, word, word)
    changed = row[:4] + b'\x09\x00' + row[6:]
    stamp = (17).to_bytes(8, 'little')
    for data, outer, inner, result, expected in [
        (entry * 2, 0, 0, 19, row + stamp + changed + bytes(8)),
        (entry * 2, 0, 1, 19, entry + changed + stamp),
        (entry * 2, 0, 2, None, entry + changed + bytes(8)),
        (entry * 2, 1, 0, None, entry + changed + bytes(8)),
        (entry + invalid, 0, 0, None, entry + invalid),
    ]:
        nested_edit(data, (outer, inner), result, expected)

    accumulate = probe('accumulate', word, word, word)
    updated = row[:6] + struct.pack('<hQ', -1, 49)
    accumulate(marked + entry, (0, 0), 2, updated + changed + bytes(8))
    accumulate(marked + entry, (0, 2), None, marked + entry)
    full = row[:6] + struct.pack('<h', 32767)
    accumulate(full + bytes(8) + entry, (0, 0), None,
               full + struct.pack('<Q', 42) + changed + bytes(8))

    mirror = probe('mirror', word, word)
    mirror(row * 2, (1,), 4, row + row[:4] + row[6:] * 2)
    mirror(row * 2, (2,), None, row * 2)
    invalid_sibling = row + bytes([2]) + row[1:]
    mirror(invalid_sibling, (1,), None, invalid_sibling)


def copies(dll, probe, calls):
    fn = dll.vive_increment
    fn.argtypes, fn.restype = [ptr, size_t, word, c.POINTER(c.c_int32)], c.c_bool
    values = (c.c_int32 * 2)(10, 2**31-1)
    before = bytes(values)
    result = c.c_int32()
    assert fn(values, 2, 0, c.byref(result)) and values[0] == result.value == 11
    changed = bytes(values)
    calls.append(Call('increment', ('hex:' + before.hex(), 0), 11, changed))
    assert not fn(values, 2, 1, c.byref(result)) and values[1] == 2**31-1 and result.value == 11
    calls.append(Call('increment', ('hex:' + changed.hex(), 1), None, changed))
    assert not fn(values, 2, 0, c.cast(values, c.POINTER(c.c_int32))) and values[0] == 11
    fn = dll.vive_length
    fn.argtypes, fn.restype = [ptr, size_t, word, word, c.POINTER(word)], c.c_bool
    data = (word * 4)()
    n = word(9)
    assert fn(c.byref(data, 1), 31, 7, 3, c.byref(n)) and n.value == 3
    assert fn(None, 0, 0, 0, c.byref(n)) and n.value == 0
    snapshot = probe('snapshot', short, word)
    frame = struct.pack("<BBhhh", 7, 0xab, 6, -4, 12)
    edited_frame = frame[:4] + struct.pack("<h", 9) + frame[6:]
    snapshot(frame, (0,), -4, edited_frame)
    snapshot(frame * 2, (1,), -4, frame + edited_frame)
    snapshot(frame + b"!", (0,), None, frame + b"!")
    snapshot(frame, (1,), None, frame)
    copy = dll.vive_copy_frames
    copy.argtypes, copy.restype = [ptr, size_t, ptr, size_t, word, word, word], c.c_bool
    class FrameRow(c.Structure):
        _fields_ = [('tag', c.c_uint8), ('samples', short * 3)]

    src = (FrameRow * 2).from_buffer_copy(bytes(8) + frame)
    dst = (word * 3)(0, 0, 0x5a00)
    assert copy(dst, 3, src, 2, 2, 1, 1)
    copied = bytes(16) + frame[:1] + b"\x5a" + frame[2:]
    assert bytes(dst) == copied
    assert not copy(dst, 3, src, 2, 2, 0, 2)
    assert not copy(dst, 3, src, 2, 1 << 61, 1, 1)
    assert copy(dst, 3, src, 2, 3, 2, 0)
    assert bytes(dst) == copied
    class Pair(c.Structure):
        _fields_ = [('left', c.c_uint32), ('right', c.c_uint32)]

    pairs = dll.vive_copy_pairs
    pairs.argtypes, pairs.restype = [ptr, size_t, ptr, size_t, word, word], c.c_bool
    src = (c.c_uint32 * 10)(*range(1, 11))
    rows = (Pair * 5).from_buffer_copy(src)
    for ndst, nsrc, complete in ((5, 5, True), (5, 3, False), (3, 5, False)):
        dst = (c.c_uint32 * 10)()
        assert pairs(dst, ndst, rows, nsrc, 1, 4) == complete
        final_pair = [7, 8] if complete else [0, 0]
        assert list(dst) == [0, 0, 3, 4, 5, 6, *final_pair, 0, 0]
    window = dll.vive_fill_window
    window.argtypes, window.restype = [ptr, size_t], c.c_bool
    for capacity in (17, 20):
        dst = (c.c_uint32 * 20)(*range(20))
        assert window(dst, capacity) == (capacity >= 19)
        stop = min(capacity, 19)
        assert list(dst) == [0] + [0xa5c30719] * (stop - 1) + list(range(stop, 20))
    pad = dll.vive_pad_and_terminate
    pad.argtypes, pad.restype = [ptr, size_t, word, word, ptr], c.c_bool
    for capacity, expected in ((4, b"x   xx"), (6, b"x    \0")):
        dst, cursor = (c.c_uint8 * 6).from_buffer_copy(b"xxxxxx"), word()
        assert pad(dst, capacity, 1, 5, c.byref(cursor))
        assert cursor.value == min(capacity, 5) and bytes(dst) == expected
    fill = dll.vive_fill_pairs
    fill.argtypes, fill.restype = [ptr, size_t, word, word], c.c_bool
    for stop in (5, 6):
        rows = (Pair * 5).from_buffer_copy(src)
        assert fill(rows, 5, 1, stop) == (stop == 5)
        assert bytes(rows) == bytes(src)[:8] + b"\xab" * 32
    span = dll.vive_copy_span
    span.argtypes, span.restype = [ptr, size_t, ptr, size_t, word], c.c_bool
    dst = (c.c_uint32 * 10)()
    assert span(dst, 10, src, 10, 7)
    assert list(dst) == [0, 0, *range(2, 9), 0]
    assert span(dst, 2, src, 1, 0)
    values = dll.vive_copy_values
    values.argtypes, values.restype = [ptr, size_t, ptr, size_t, word, ptr], c.c_bool
    last = c.c_uint32(71)
    # No elements are read. The supplied extent must still be representable
    # and a nonempty view must start at an aligned address.
    for start, count in ((src, 1 << 62), (ptr(-4), 2), (c.byref(src, 1), 1)):
        assert not values(None, 0, start, count, 0, c.byref(last)) and last.value == 71
    assert values(None, 0, None, 0, 0, c.byref(last)) and last.value == 0
    assert values(dst, 10, src, 10, 9, c.byref(last)) and last.value == 9
    assert list(dst) == [*range(1, 10), 0]
    digits = dll.vive_copy_digits
    digits.argtypes, digits.restype = [ptr, size_t, ptr, size_t, word], c.c_bool
    dst = (c.c_uint8 * 4)()
    assert not digits(dst, 4, (c.c_uint8 * 4)(3, 7, 10, 8), 4, 4)
    assert list(dst) == [3, 7, 0, 0]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        dll = load_workers(CORE, os.environ.get('CC', 'clang'), tmp, SOURCE)
        calls = []
        probe = partial(byte_probe, dll, calls)
        inline_arrays(dll, probe)
        readings(probe)
        scalar_reads(dll, calls)
        ordered_rows(probe)
        record_fields(dll, probe)
        copies(dll, probe, calls)
        check_calls(SOURCE, calls, CORE)
    print(f'Reference and native C matched {len(calls)} object view results and byte images.')


if __name__ == '__main__':
    main()
