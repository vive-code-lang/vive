"""Compare typed reads and writes with byte-level Reference observations."""
import ctypes as c
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'access.vive'


def byte_probe(dll, name, result_type, *inputs):
    native = getattr(dll, 'vive_' + name)
    native.argtypes = [c.c_void_p, c.c_size_t, *inputs, c.POINTER(result_type)]
    native.restype = c.c_bool

    def compare(data, args, result, updated, *, fault=False):
        backing = c.create_string_buffer(data, len(data))
        out = result_type(71)
        ok = native(backing, len(data), *args, c.byref(out))
        assert (ok, out.value, bytes(backing)) == (
            result is not None, 71 if result is None else result, updated), (name, args)
        observed = subprocess.run([VIVE, 'opt', 'inspect', SOURCE, name,
            '--emit', 'reference', '--', 'hex:' + data.hex(), *map(str, args)], capture_output=True)
        if fault:
            assert observed.returncode == 1 and b'fault in procedure' in observed.stderr
        else:
            observed.check_returncode()
            ref = json.loads(observed.stdout)
            assert (ref['result'], ref['mutableBytes']) == (result, [list(updated)]), (name, args)

    return compare


def inline_arrays(dll, root):
    edit = byte_probe(dll, 'packet_edit', c.c_uint64, c.c_uint64, c.c_uint64)
    before = bytes(range(16))
    windows = byte_probe(dll, 'field_windows', c.c_uint64, c.c_uint64, c.c_uint64)
    initial = before * 2
    # Both the array view and the original tags overlap the destination.
    shift = byte_probe(dll, 'shift_packet', c.c_uint64, c.c_uint64)
    shift(initial, (8,), struct.unpack('=I', before[:4])[0],
          before[:8] + before[4:] + before[12:] + initial[24:])
    changed = before + struct.pack('=II', 81, 8)
    tail = bytes([7, 7]) + before[14:]
    windows(initial, (1, 2), 93, changed + struct.pack('=I', 93) + tail)
    windows(initial, (2, 0), None, initial)
    windows(initial, (1, 3), None, changed + before[8:12] + tail)
    windows(initial, (1, 1), None, changed + before[8:12] + tail, fault=True)
    snapshot = byte_probe(dll, 'field_snapshot', c.c_uint64, c.c_uint64, c.c_uint64)
    snapshot(initial, (1, 1), None, initial, fault=True)
    split = byte_probe(dll, 'mark_split', c.c_uint64, c.c_uint64)
    mark = struct.pack('=I', 0x87654321)
    split(initial, (0,), 0x87654321, mark + initial[4:28] + bytes([9]) + initial[29:])
    split(initial, (2,), None, initial[:8] + mark + initial[12:])
    window = byte_probe(dll, 'byte_windows', c.c_uint64, c.c_uint64, c.c_uint64)
    window(b'', (0, 0), 0, b'')
    data = bytes(range(32))
    window(data, (1, 1), 32, bytes([5]) + data[1:-1] + bytes([19]))
    window(data, (2, 0), 32, bytes([5]) + data[1:])
    window(data, (1, 2**64 - 1), None, data)
    regions = byte_probe(dll, 'mark_regions', *[c.c_uint64] * 4)
    regions(data, (3, 16, 2), 5, data[:8] + struct.pack('=I', 17) + data[12:16] +
            struct.pack('=Q', 42) + data[24:])
    regions(b'', (0, 0, 0), 0, b'')
    for args in ((5, 16, 2), (1, 4, 1), (1, 16, 2**64 - 1), (1, 33, 0)):
        regions(data, args, None, data)
    payload = byte_probe(dll, 'mark_payload', c.c_uint64, c.c_uint64)
    payload(data, (8,), 8, bytes([23]) + data[1:8] + struct.pack('=I', 7) +
            data[12:16] + struct.pack('=Q', 5) + data[24:])
    payload(data, (24,), None, data)
    payload(data, (2**64 - 1,), None, data)
    spread = byte_probe(dll, 'spread_rows', c.c_uint64, c.c_uint64, c.c_uint64)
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
    broadcast.argtypes, broadcast.restype = [Columns, c.c_void_p, c.c_size_t], c.c_bool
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

    adjacent = byte_probe(dll, 'adjacent', c.c_uint64, c.c_uint64)
    adjacent(before, (2,), 3, before[:2] + before[:1] + before[3:])
    adjacent(before, (16,), None, before)

    append = byte_probe(dll, 'append_reading', c.c_uint64, c.c_uint64)
    append(before, (1,), 2, before[:3] + b'def' + before[6:])
    append(before, (2,), None, before)

    bump = byte_probe(dll, 'bump_reading', c.c_uint64)
    bump(before, (), 2, before[:8] + bytes([9]) + before[9:])
    bump(before[:8], (), None, before[:8])

    mark = byte_probe(dll, 'mark_readings', c.c_uint64, c.c_uint64)
    mark(b'abcde', (0,), 3, b'ab\xffde')
    mark(b'abcde', (1,), 5, b'abcd\xff')
    mark(b'ab', (0,), 0, b'ab')

    fields = """record Row repr C x:array<u32,2> y:array<u32,2> derive copy forget
private fn update(edit a:mutview<u32>, edit b:mutview<u32>)
  a[0] = 3
  b[0] = 4
fn both(edit row:Row)
  update(edit row.x, edit row.y)?
"""
    mixed = fields.replace('a:mutview<u32>', 'a:mutview<array<u32,2>>').replace(
        'a[0] = 3', 'let child:mutview<u32>\n  view.project child a 0 ?\n  child[0] = 3')
    escape = """proc borrow in data:mutbytes child?:bytes@data ok = child err =
  bytes.window child data 0 1 ?
  return ok
end
fn length(edit data:mutbytes) -> n:word
  let child:bytes
  invoke borrow data child ?
  return child.len
"""
    window = '''private fn change(edit view:mutbytes)
  view[0] = 9
fn caller(edit data:mutbytes)
  change(edit data[0,1])?
'''
    ambiguous = """record T repr C n:word derive copy forget
fn borrow<R>(data:bytes) -> rows:view<R>@data
  view.open rows data 0 1 ?
fn count<T>(rows:view<T>) -> n:word = rows.len
fn run(data:bytes) -> n:word = count(borrow(data)?)?
"""
    slice_loan = """fn count(data:view<word>) -> n:word = data.len
fn caller(data:slice<word>) -> n:word = count(data)?
"""
    packed = """private fn copy_field(src:bytes<u16le>, edit dst:mutbytes<u16le>)
  dst[0] = src[0]
fn duplicate(edit data:array<u8,5>)
  copy_field(data[0,2], edit data[2,2])?
  invoke copy_field(data[1..3], edit data[3..5]) ?
"""
    probe = root / 'loans.vive'
    for text, accepted in ((fields, True), (escape, True), (window, True),
                           (packed, True), (packed.replace('2,2', '1,2'), False),
                           (packed.replace('3..5', '2..4'), False),
                           (slice_loan.replace('view<', 'mutview<'), False),
                           (slice_loan.replace('<word>', '<bool>'), False),
                           (ambiguous, False), (ambiguous.replace("count(borrow", "count<T>(borrow"), True),
                           (window.replace('edit data[', 'data['), False),
                           (window.replace('0,1', '0..1'), True),
                           (fields.replace('row.y', 'row.x'), False),
                           (mixed, True), (mixed.replace('row.y', 'row.x'), False),
                           (fields.replace('edit row:Row', 'row:ref<Row>'), False),
                           (fields.replace('y:array<u32', 'y:array<u16'), False),
                           (escape.replace('edit data:mutbytes', 'edit data:array<u8,2>'), False)):
        probe.write_text(text)
        chk = subprocess.run([VIVE, 'check', probe], capture_output=True, text=True)
        assert chk.returncode == (0 if accepted else 1), (text, chk.stderr)
        if text == packed:
            proof = json.loads(subprocess.check_output([VIVE, 'coverage', probe, 'duplicate']))
            assert proof['exports'][0]['proofs']['sourceFramed']['status'] == 'proved'

    for index in ('next(edit c.at)?', 'sqrt(f32(next(edit c.at)?)).bits'):
        probe.write_text(f"""record Cursor at:word derive copy forget
record Reader rows:slots<cell<word>> cursor:Cursor
private fn next(edit n:word) -> i:word
  n += 1
  return 0
fn read_one(edit r:Reader) -> value:word
  place c = r.cursor
  return r.rows[c.at][{index}]
""")
        proof = json.loads(subprocess.check_output([VIVE, 'coverage', probe, 'read_one']))
        assert proof['exports'][0]['proofs']['sourceFramed']['status'] == 'proved'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        names = ('label_mask', 'same_samples', 'has_marker', 'is_suffix', 'replace', 'increment', 'advance_row', 'latest', 'read_pair', 'length', 'field_edit', 'update_batch',
                 'visit_sample', 'history_read', 'nested_edit', 'accumulate', 'copy_history', 'order_rows', 'middle_key', 'order_ties', 'mirror', 'snapshot', 'copy_frames',
                 'edit_pairs', 'copy_pairs', 'fill_pairs', 'fill_window', 'copy_values', 'copy_digits', 'copy_span',
                 'broadcast', 'shift_packet', 'field_windows', 'field_snapshot', 'mark_split', 'packet_edit', 'adjacent', 'byte_windows', 'mark_regions', 'mark_payload', 'spread_rows',
                 'replace_reading', 'readings_total', 'copy_float', 'append_reading', 'bump_reading', 'mark_readings')
        pairs = [s for name in names for s in (name, 'vive_' + name)]
        subprocess.run([NATIVE, 'export-many', SOURCE, root, *pairs], check=True)
        library = root / 'views.so'
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                        '-I', CORE / 'runtime', *sorted(root.glob('*.c')), '-o', library], check=True)
        dll = c.CDLL(str(library))
        inline_arrays(dll, root)
        data = bytes(range(1, 8))
        total = byte_probe(dll, 'readings_total', c.c_uint64)
        total(data, (), 0x010203 + 0x040506 + 0x0201 + 0x0403 + 0x0605 + 7, data)
        total(b'\x08\x09', (), 8 + 9 + 0x0908, b'\x08\x09')
        replace_field = byte_probe(dll, 'replace_reading', *[c.c_uint64] * 5)
        replace_field(data, (1, 1, 0, 0xABCDEF), 0x040506, bytes.fromhex('010203abcdef07'))
        for args in ((2, 1, 0, 0), (1, 1, 2**64 // 3 + 1, 0), (0, 1, 0, 1 << 24)):
            replace_field(data, args, None, data)
        nan = struct.pack('<I', 0x7F800001)
        copy_float = byte_probe(dll, 'copy_float', c.c_uint64, c.c_uint64)
        copy_float(bytes(4) + nan, (1,), 0x7F800001, nan * 2)
        copy_float(bytes(4) + nan, (2**62 + 1,), None, bytes(4) + nan)
        advance = byte_probe(dll, 'advance_row', c.c_int32)
        advance(struct.pack('=2i', 0, 19), (), 19, struct.pack('=2i', 1, 0))
        advance(struct.pack('=2i', 1, 19), (), None, struct.pack('=2i', 2, 19))
        ptr, size, word, short = c.c_void_p, c.c_size_t, c.c_uint64, c.c_int16
        marker = byte_probe(dll, 'has_marker', word)
        for data, expected in ((b'X\0y', 1), (b'Xz', 0), (b'X', None)):
            marker(data, (), expected, data)
        suffix = byte_probe(dll, 'is_suffix', word)
        for data, expected in ((b'.\0', 1), (b'!\0', 0), (b'', 1), (b'abcde', None)):
            suffix(data, (), expected, data)
        label = byte_probe(dll, 'label_mask', word)
        for data, expected in ((b'A\0B', 19), (b'A\0C', 8), (b'', 20), (b'A', 16)):
            label(data, (), expected, data)
        match = byte_probe(dll, 'same_samples', word, word, word, word)
        data = struct.pack('=4h', -255, -255, -255, 1)
        for args, expected in (((0, 4, 0), 1), ((2, 1, 2), 1), ((2, 1, 3), 0), ((3, 1, 3), 0)):
            match(data, args, expected, data)
        for name, cases in (('read_pair', ((1, 31), (2, 17))),
                            ('latest', ((0, 17), (1, 0), (2, 31))),
                            ('edit_pairs', ((0, 17), (1, 22), (2, 10)))):
            read = getattr(dll, 'vive_' + name)
            read.argtypes, read.restype = [word, c.POINTER(word)], c.c_bool
            for i, expected in cases:
                out = word()
                assert read(i, c.byref(out)) and out.value == expected
                ref = subprocess.check_output([VIVE, 'run', SOURCE, name, str(i)])
                assert json.loads(ref) == {'status': 'ok', 'result': expected}
        sort = byte_probe(dll, 'order_rows', word, word)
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
        middle = byte_probe(dll, 'middle_key', word, word, word, word)
        data = encoded([(2, 1, 0), (2, 1, 1), (2, 3, 2)])
        middle(data, (0, 1, 2), 1, data)
        middle(data, (2, 1, 0), 0, data)
        middle(data, (0, 1, 3), None, data)
        ties = byte_probe(dll, 'order_ties', word, word, word, word)
        rows = [(key, 0, i) for i, key in enumerate((3, 1, 1, 2, 1, 0))]
        data = encoded(rows)
        ties(data, (6, 1, 5), 6, encoded([rows[i] for i in (0, 2, 4, 1, 3, 5)]))
        ties(data, (6, 6, 6), 6, data)
        for first, end in ((4, 2), (1, 7)):
            ties(data, (6, first, end), None, data)
        replace = byte_probe(dll, 'replace', short, word, word, short)
        row = bytes.fromhex('00 ab 01 00 02 00 fe ff')
        updated = bytes.fromhex('01 ab fd ff fd ff fd ff')
        for data, offset, count, value, success in [
            (row, 0, 1, -3, True), (row, 0, 1, -1001, False), (row * 2, 1, 1, -3, False),
            (row, 0, 2**64-1, -3, False), (row, 0, 0, -3, False),
            (bytes([2])+row[1:], 0, 1, -3, False), (row[:2]+b'\xff\x7f'+row[4:], 0, 1, -3, False),
        ]:
            replace(data, (offset, count, value), -2 if success else None, updated if success else data)

        visit_sample = byte_probe(dll, 'visit_sample', word, word, word)
        changed = bytes([1]) + row[1:]
        bad = bytes([2]) + row[1:]
        for data, index, mode, result, expected in [
            (row, 0, 0, 1, changed), (row, 0, 1, 3, changed), (row, 0, 2, None, row),
            (row, 1, 0, 2, row), (bad, 0, 0, 2, bad),
        ]:
            visit_sample(data, (index, mode), result, expected, fault=(mode == 2))

        copy_history = byte_probe(dll, 'copy_history', short, word)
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

        field_edit = byte_probe(dll, 'field_edit', word, word)
        entry = row + bytes(8)
        other = b'\x01' + entry[1:]
        edited = b'\x01' + row[1:] + (42).to_bytes(8, 'little')
        invalid = entry[:2] + b'\xff\x7f' + entry[4:]
        marked = row + (7).to_bytes(8, 'little')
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

        read = byte_probe(dll, 'history_read', word, word, word)
        for args, result in (((0, 1), 4), ((0, 2), 2), ((1, 0), 1)):
            read(entry * 2, args, result, entry * 2)
        read(entry + invalid, (0, 0), 1, entry + invalid)
        for name in ('history_read', 'field_windows', 'mark_split'):
            proof = json.loads(subprocess.check_output([VIVE, 'coverage', SOURCE, name]))
            assert proof['exports'][0]['proofs']['sourceFramed']['status'] == 'proved'

        nested_edit = byte_probe(dll, 'nested_edit', word, word, word)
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

        accumulate = byte_probe(dll, 'accumulate', word, word, word)
        updated = row[:6] + struct.pack('<hQ', -1, 49)
        accumulate(marked + entry, (0, 0), 2, updated + changed + bytes(8))
        accumulate(marked + entry, (0, 2), None, marked + entry)
        full = row[:6] + struct.pack('<h', 32767)
        accumulate(full + bytes(8) + entry, (0, 0), None,
                   full + struct.pack('<Q', 42) + changed + bytes(8))

        fn = dll.vive_increment
        fn.argtypes, fn.restype = [ptr, size, word, c.POINTER(c.c_int32)], c.c_bool
        values = (c.c_int32 * 2)(10, 2**31-1)
        result = c.c_int32()
        assert fn(values, 2, 0, c.byref(result)) and values[0] == result.value == 11
        assert not fn(values, 2, 1, c.byref(result)) and values[1] == 2**31-1 and result.value == 11
        assert not fn(values, 2, 0, c.cast(values, c.POINTER(c.c_int32))) and values[0] == 11
        fn = dll.vive_length
        fn.argtypes, fn.restype = [ptr, size, word, word, c.POINTER(word)], c.c_bool
        data = (word * 4)()
        n = word(9)
        assert fn(c.byref(data, 1), 31, 7, 3, c.byref(n)) and n.value == 3
        assert fn(None, 0, 0, 0, c.byref(n)) and n.value == 0
        snapshot = byte_probe(dll, 'snapshot', short, word)
        frame = struct.pack("<BBhhh", 7, 0xab, 6, -4, 12)
        edited_frame = frame[:4] + struct.pack("<h", 9) + frame[6:]
        snapshot(frame, (0,), -4, edited_frame)
        snapshot(frame * 2, (1,), -4, frame + edited_frame)
        snapshot(frame + b"!", (0,), None, frame + b"!")
        snapshot(frame, (1,), None, frame)
        copy = dll.vive_copy_frames
        copy.argtypes, copy.restype = [ptr, size, ptr, size, word, word, word], c.c_bool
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
        pairs.argtypes, pairs.restype = [ptr, size, ptr, size, word, word], c.c_bool
        src = (c.c_uint32 * 10)(*range(1, 11))
        rows = (Pair * 5).from_buffer_copy(src)
        for ndst, nsrc, complete in ((5, 5, True), (5, 3, False), (3, 5, False)):
            dst = (c.c_uint32 * 10)()
            assert pairs(dst, ndst, rows, nsrc, 1, 4) == complete
            final_pair = [7, 8] if complete else [0, 0]
            assert list(dst) == [0, 0, 3, 4, 5, 6, *final_pair, 0, 0]
        window = dll.vive_fill_window
        window.argtypes, window.restype = [ptr, size], c.c_bool
        for capacity in (17, 20):
            dst = (c.c_uint32 * 20)(*range(20))
            assert window(dst, capacity) == (capacity >= 19)
            stop = min(capacity, 19)
            assert list(dst) == [0] + [0xa5c30719] * (stop - 1) + list(range(stop, 20))
        fill = dll.vive_fill_pairs
        fill.argtypes, fill.restype = [ptr, size, word, word], c.c_bool
        for stop in (5, 6):
            rows = (Pair * 5).from_buffer_copy(src)
            assert fill(rows, 5, 1, stop) == (stop == 5)
            assert bytes(rows) == bytes(src)[:8] + b"\xab" * 32
        span = dll.vive_copy_span
        span.argtypes, span.restype = [ptr, size, ptr, size, word], c.c_bool
        dst = (c.c_uint32 * 10)()
        assert span(dst, 10, src, 10, 7)
        assert list(dst) == [0, 0, *range(2, 9), 0]
        assert span(dst, 2, src, 1, 0)
        values = dll.vive_copy_values
        values.argtypes, values.restype = [ptr, size, ptr, size, word, ptr], c.c_bool
        last = c.c_uint32(71)
        # No elements are read. The supplied extent must still be representable
        # and a nonempty view must start at an aligned address.
        for start, count in ((src, 1 << 62), (ptr(-4), 2), (c.byref(src, 1), 1)):
            assert not values(None, 0, start, count, 0, c.byref(last)) and last.value == 71
        assert values(None, 0, None, 0, 0, c.byref(last)) and last.value == 0
        assert values(dst, 10, src, 10, 9, c.byref(last)) and last.value == 9
        assert list(dst) == [*range(1, 10), 0]
        digits = dll.vive_copy_digits
        digits.argtypes, digits.restype = [ptr, size, ptr, size, word], c.c_bool
        dst = (c.c_uint8 * 4)()
        assert not digits(dst, 4, (c.c_uint8 * 4)(3, 7, 10, 8), 4, 4)
        assert list(dst) == [3, 7, 0, 0]
        mirror = byte_probe(dll, 'mirror', word, word)
        mirror(row * 2, (1,), 4, row + row[:4] + row[6:] * 2)
        mirror(row * 2, (2,), None, row * 2)
        invalid_sibling = row + bytes([2]) + row[1:]
        mirror(invalid_sibling, (1,), None, invalid_sibling)
        invalid = root / 'invalid.vive'
        invalid.write_text("""fn use<T>(data:bytes<u16le>, x:T) -> n:word = data[0]
fn test(data:bytes<u16be>) -> n:word = use(data[..1], 0)?
""")
        mismatch = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert mismatch.returncode and 'bytes<u16le>' in mismatch.stderr and 'bytes<u16be>' in mismatch.stderr
        invalid.write_text("""private record Position anchored mutbytes<u16le> index:word
fn skip(edit data:mutbytes<u16le>, pos:Position@data)
  clear(edit data)?
fn clear(edit data:mutbytes<u16le>)
  data[0] = 0
""")
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode and 'live record position' in check.stderr, check.stderr
        invalid.write_text("""fn overwrite(rows:view<u32>)
  let child:mutview<u32>
  view.open child rows 0 1 ?
  child[0] = 9
""")
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'mutable parent' in check.stderr, check.stderr
        invalid.write_text("""private fn copy_first(src:view<u32>, dst:mutview<u32>)
  dst[0] = src[0]
fn overlap(rows:mutview<u32>)
  copy_first(rows, rows)?
""")
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'duplicate slot' in check.stderr, check.stderr
        for fields in ('flag:bool', 'value:range<0,7>', 'tag:u8 value:u32'):
            invalid.write_text(f"""record Row repr C {fields} derive copy forget
fn raw(edit rows:mutview<Row>)
  let dst:mutbytes
  view.project dst rows 0 ?
  dst[0] = 9
""")
            check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
            assert check.returncode == 1 and 'unrestricted fields and no padding' in check.stderr, check.stderr
        # Both integers admit every bit pattern. Their combination can still have padding.
        pair = f"""import {os.path.relpath(CORE / 'std/byte_views.vive', root)}
record Pair<T> repr C first:T second:u32 derive copy forget
fn raw<T>(rows:view<Pair<T>>) -> data:bytes@rows
  return view_bytes(rows)?
fn size(rows:view<Pair<u32>>) -> n:word
  data := raw(rows)?
  return data.len
"""
        invalid.write_text(pair)
        subprocess.run([VIVE, 'check', invalid], check=True, capture_output=True)
        invalid.write_text(pair.replace('Pair<u32>', 'Pair<u8>'))
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'unrestricted fields and no padding' in check.stderr, check.stderr
        invalid.write_text('''proc region in data:mutbytes out?:view<u32>@data ok = out err =
  view.open out data 0 1 ?
  return ok
end

fn modify(data:mutbytes) -> out:u32
  let bank:mutview<u32>
  invoke region data bank ?
  return bank[0]
''')
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'exact descriptor type' in check.stderr, check.stderr
        invalid.write_text('''proc invalid in data:mutbytes out?:u32 ok = out err =
  locals view:mutview<u32> child:mutview<u32> n:word
  view.open view data 0 1 ?
  view.project child view 0 ?
  bytes.load n data 0 ?
  view.read out child 0 ?
  return ok
end
''')
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'live mutable window' in check.stderr, check.stderr
        for left, right in [('view<f64>', 'view<f64>'), ('view<Padded>', 'view<Padded>'),
                            ('view<range<-1,1>>', 'view<range<-1,1>>'), ('view<u16>', 'view<i16>'),
                            ('i8[]', 'bytes'), ('bytes', 'u16[2]'), ('mutbytes', 'view<Padded>')]:
            invalid.write_text('record Padded repr C a:u8 b:word derive copy forget\n'
                               f'fn different(a:{left}, b:{right}) -> result:word = a != b\n')
            check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
            assert check.returncode and 'same unrestricted integer type' in check.stderr, check.stderr
        for elem, reason in [('f64', 'not an integer'), ('range<-1,1>', 'unrestricted fields')]:
            invalid.write_text('fn different<T>(a b:view<T>) -> result:word = a != b\n'
                               f'fn test(a b:view<{elem}>) -> result:word = different(a,b)?\n')
            check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
            assert check.returncode and reason in check.stderr, check.stderr
    print('Typed views preserve padding, reject invalid objects and enforce exclusive access.')


if __name__ == '__main__':
    main()
