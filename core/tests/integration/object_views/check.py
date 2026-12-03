"""Compare typed reads and writes with byte-level Reference observations."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'access.vive'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        names = ('replace', 'increment', 'length', 'field_edit', 'update_batch',
                 'visit_sample', 'copy_history')
        pairs = [s for name in names for s in (name, 'vive_' + name)]
        subprocess.run([NATIVE, 'export-many', SOURCE, root, *pairs], check=True)
        library = root / 'views.so'
        subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                        '-I', CORE / 'runtime', *sorted(root.glob('*.c')), '-o', library], check=True)
        dll = c.CDLL(str(library))
        ptr, size, word, short = c.c_void_p, c.c_size_t, c.c_uint64, c.c_int16
        fn = dll.vive_replace
        fn.argtypes, fn.restype = [ptr, size, word, word, short, c.POINTER(short)], c.c_bool
        row = bytes.fromhex('00 ab 01 00 02 00 fe ff')
        updated = bytes.fromhex('01 ab fd ff fd ff fd ff')
        for data, offset, count, value, success in [
            (row, 0, 1, -3, True), (row, 0, 1, -1001, False), (row * 2, 1, 1, -3, False),
            (row, 0, 2**64-1, -3, False), (row, 0, 0, -3, False),
            (bytes([2])+row[1:], 0, 1, -3, False), (row[:2]+b'\xff\x7f'+row[4:], 0, 1, -3, False),
        ]:
            backing = (word * (len(data)//8)).from_buffer_copy(data)
            out = short(71)
            ok = fn(backing, len(data), offset, count, value, c.byref(out))
            assert ok == success and out.value == (-2 if success else 71)
            assert bytes(backing) == (updated if success else data)
            ref = json.loads(subprocess.check_output([VIVE, 'opt', 'inspect', SOURCE, 'replace',
                '--emit', 'reference', '--', 'hex:'+data.hex(), str(offset), str(count), str(value)]))
            assert ref['result'] == (-2 if success else None) and ref['mutableBytes'] == [list(bytes(backing))]
        fn = dll.vive_visit_sample
        fn.argtypes, fn.restype = [ptr, size, word, word, c.POINTER(word)], c.c_bool
        changed = bytes([1]) + row[1:]
        bad = bytes([2]) + row[1:]
        for data, index, mode, result, expected in [
            (row, 0, 0, 1, changed), (row, 0, 1, 3, changed), (row, 0, 2, None, row),
            (row, 1, 0, 2, row), (bad, 0, 0, 2, bad),
        ]:
            backing = word.from_buffer_copy(data)
            out = word(99)
            ok = fn(c.byref(backing), len(data), index, mode, c.byref(out))
            assert ok == (result is not None) and out.value == (result if ok else 99)
            assert bytes(backing) == expected
            observed = subprocess.run([VIVE, 'opt', 'inspect', SOURCE, 'visit_sample',
                '--emit', 'reference', '--', 'hex:'+data.hex(), str(index), str(mode)], capture_output=True)
            if mode == 2:
                assert observed.returncode == 1 and b'fault in procedure' in observed.stderr
                continue
            observed.check_returncode()
            ref = json.loads(observed.stdout)
            assert ref['result'] == result and ref['mutableBytes'] == [list(expected)]
        fn = dll.vive_copy_history
        fn.argtypes, fn.restype = [ptr, size, word, c.POINTER(short)], c.c_bool
        first = row + bytes(8)
        for last, index, expected in (
            (row, 1, row[:4] + row[6:] * 2),
            (row, 2, None),
            (bytes([2]) + row[1:], 1, None),
            (row[:2] + b'\xff\x7f' + row[4:], 1, None),
        ):
            data = first + last + bytes(8)
            backing = (word * 4).from_buffer_copy(data)
            out = short(71)
            ok = fn(backing, len(data), index, c.byref(out))
            assert ok == (expected is not None) and out.value == (-2 if ok else 71)
            assert bytes(backing) == (first + expected + bytes(8) if ok else data)
            ref = json.loads(subprocess.check_output([VIVE, 'opt', 'inspect', SOURCE, 'copy_history',
                '--emit', 'reference', '--', 'hex:'+data.hex(), str(index)]))
            assert ref['result'] == (-2 if ok else None) and ref['mutableBytes'] == [list(bytes(backing))]
        fn = dll.vive_field_edit
        fn.argtypes, fn.restype = [ptr, size, word, c.POINTER(word)], c.c_bool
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
            backing = (word * 4).from_buffer_copy(first + other)
            out = word(71)
            assert fn(backing, 32, index, c.byref(out)) == (result is not None)
            assert bytes(backing) == expected
            assert out.value == (result if result is not None else 71)
            ref = json.loads(subprocess.check_output([VIVE, 'opt', 'inspect', SOURCE, 'field_edit',
                '--emit', 'reference', '--', 'hex:'+(first + other).hex(), str(index)]))
            assert ref['result'] == result and ref['mutableBytes'] == [list(expected)]
        fn = dll.vive_update_batch
        fn.argtypes, fn.restype = [ptr, word, c.POINTER(word)], c.c_bool
        batch = (word * 4).from_buffer_copy(marked + other)
        previous = word(19)
        assert not fn(batch, 2, c.byref(previous)) and previous.value == 19
        assert bytes(batch) == marked + other
        assert fn(batch, 0, c.byref(previous)) and previous.value == 7
        assert batch[1] == 8 and bytes(batch)[0] == 1 and bytes(batch)[16:] == other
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
        invalid = root / 'invalid.vive'
        invalid.write_text('''proc invalid in data:mutbytes out?:u32 ok = out err =
  locals view:mutview<u32> n:word
  view.open view data 0 1 ?
  bytes.load n data 0 ?
  view.read out view 0 ?
  return ok
end
''')
        check = subprocess.run([VIVE, 'check', invalid], text=True, capture_output=True)
        assert check.returncode == 1 and 'live mutable window' in check.stderr, check.stderr
    print('Typed views preserve padding, reject invalid objects and enforce exclusive access.')


if __name__ == '__main__':
    main()
