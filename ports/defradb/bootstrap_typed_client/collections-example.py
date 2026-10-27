"""Open the same row and field numbers in two differently typed collections."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def scoped(scope, body):
    return bytes([1, 10, scope]) + body


def schema(first_kind):
    return bytes([1, 8, 4, 0, first_kind, 1, 2, 2, 3, 3, 3])


def insert(field):
    return bytes([1, 1, 0, 0]) + frame(field)


def run(exe, path, *commands):
    return subprocess.run([exe, '--journal', path], input=b''.join(map(frame, commands)),
                          stdout=subprocess.PIPE, check=True).stdout


with tempfile.TemporaryDirectory() as directory:
    exe = Path(sys.argv[1]).resolve()
    store = Path(directory) / 'collections'
    number = b'\x01' + (-7).to_bytes(8, 'big', signed=True)
    flag = b'\x02\x00'
    ok = frame(b'\x00\x00')
    assert run(exe, store, bytes([1, 9, 1]), schema(1), scoped(1, schema(2))) == ok * 3
    integer_on_flag = bytes([1, 5, 0, 0, 0, 1, 1, 1]) + number
    assert run(exe, store, integer_on_flag, scoped(0, integer_on_flag)) == frame(b'\x00\x0b') * 2
    assert run(exe, store, insert(number), scoped(1, insert(flag))) == ok * 2
    get = bytes([1, 2, 0, 0])
    assert run(exe, store, get, scoped(1, get)) == frame(b'\x00\x00' + number) + frame(b'\x00\x00' + flag)
    print('Row 0 field 0 reopened as -7 in scope 0 and false in scope 1.')
