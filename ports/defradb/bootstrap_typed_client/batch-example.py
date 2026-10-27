"""Exercise rollback, retry and reopening of a two-row typed write batch."""
from pathlib import Path
import subprocess
import sys
import tempfile


def framed(body):
    return bytes([len(body)]) + body


def write(op, row, value):
    field = b'\x01' + value.to_bytes(8, 'big', signed=True)
    return bytes([1, op, row, 0]) + framed(field)


def batch(*members):
    return bytes([1, 6, len(members)]) + b''.join(map(framed, members))


def read(row):
    return bytes([1, 2, row, 0])


def value(number):
    return framed(b'\x00\x00\x01' + number.to_bytes(8, 'big', signed=True))


def session(exe, store, commands):
    return subprocess.run([exe, '--journal', store], input=b''.join(map(framed, commands)),
                          stdout=subprocess.PIPE, check=True).stdout


exe = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as work:
    store = Path(work) / 'typed'
    seed = batch(write(1, 0, 10), write(1, 1, 20))
    occupied = batch(write(3, 0, 99), write(1, 1, 77))
    retry = batch(write(3, 0, 11), write(3, 1, 21))
    ok = framed(b'\x00\x00')
    result = session(exe, store, [seed, occupied, read(0), read(1), retry])
    assert result == ok + framed(b'\x00\x08') + value(10) + value(20) + ok
    assert session(exe, store, [read(0), read(1)]) == value(11) + value(21)
    print('Rollback kept 10 and 20. Reopening read 11 and 21.')
