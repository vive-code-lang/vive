"""Patch a typed row twice, then read changed and preserved fields after reopening."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def document(op, *fields):
    return bytes([1, op, 0]) + b''.join(bytes([slot]) + frame(field) for slot, field in fields)


def integer(value):
    return b'\x01' + value.to_bytes(8, 'big', signed=True)


def run(executable, journal, *commands):
    return subprocess.run([executable, '--journal', journal], input=b''.join(map(frame, commands)),
                          stdout=subprocess.PIPE, check=True).stdout


with tempfile.TemporaryDirectory() as directory:
    exe = Path(sys.argv[1]).resolve()
    store = Path(directory) / 'typed'
    note = b'\x03unchanged'
    seed = document(1, (0, integer(-7)), (1, note))
    patch = document(7, (0, integer(11)))
    set_null = bytes([1, 6, 1]) + frame(document(7, (2, b'\x00')))
    assert run(exe, store, seed, patch, set_null) == frame(b'\x00\x00') * 3
    gets = [bytes([1, 2, 0, slot]) for slot in range(4)]
    expected = b''.join(frame(b'\x00\x00' + field) for field in [integer(11), note, b'\x00'])
    assert run(exe, store, *gets) == expected + frame(b'\x00\x09')
    print('Reopened row 0: 11, unchanged, null, missing.')
