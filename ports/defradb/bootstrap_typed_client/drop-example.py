"""Drop a typed collection and reopen the same handle with a different schema."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def at(scope, body):
    return bytes([1, 10, scope]) + body


def schema(first_kind):
    return bytes([1, 8, 4, 0, first_kind, 1, 2, 2, 3, 3, 3])


def insert(field):
    return bytes([1, 1, 0, 0]) + frame(field)


def run(executable, journal, *commands):
    return subprocess.run([executable, '--journal', journal], input=b''.join(map(frame, commands)),
                          stdout=subprocess.PIPE, check=True).stdout


with tempfile.TemporaryDirectory() as directory:
    exe = Path(sys.argv[1]).resolve()
    store = Path(directory) / 'typed'
    ok = frame(b'\x00\x00')
    old = b'\x03old text'
    sibling = b'\x03sibling'
    new = b'\x02\x01'
    get = bytes([1, 2, 0, 0])
    assert run(exe, store, bytes([1, 9, 1]), schema(3), insert(old), at(1, insert(sibling)),
               bytes([1, 11, 0])) == ok * 5
    assert run(exe, store, get, at(1, get)) == frame(b'\x00\x0f') + frame(b'\x00\x00' + sibling)
    assert run(exe, store, bytes([1, 9, 0]), schema(2), get, insert(new), get) == (
        ok * 2 + frame(b'\x00\x07') + ok + frame(b'\x00\x00' + new))
    print('Recreated scope 0 contains true. Scope 1 still contains sibling.')
