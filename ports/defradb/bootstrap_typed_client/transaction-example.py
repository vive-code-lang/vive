"""Run one successful and one refused transaction across two collections."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def command(op, handle, tail=b''):
    return bytes([1, op, handle]) + tail


def write(op, value):
    field = b'\x03' + value
    return command(op, 0, b'\x00' + frame(field))


def transaction(*members):
    return command(12, len(members), b''.join(
        frame(bytes([scope]) + body) for scope, body in members))


def run(*requests):
    return subprocess.run([exe, '--journal', journal], input=b''.join(map(frame, requests)),
                          stdout=subprocess.PIPE, check=True).stdout


with tempfile.TemporaryDirectory() as directory:
    exe = Path(sys.argv[1]).resolve()
    journal = Path(directory) / 'store'
    ok = frame(b'\x00\x00')
    get = command(2, 0, b'\x00')
    right_get = command(10, 1, get)
    assert run(command(9, 1), transaction(
        (0, write(1, b'left')), (1, write(1, b'right')))) == ok * 2
    assert run(transaction(
        (0, write(3, b'changed')), (1, write(1, b'occupied')))) == frame(b'\x00\x08')
    assert run(get, right_get) == frame(b'\x00\x00\x03left') + frame(b'\x00\x00\x03right')
    assert run(transaction((1, write(3, b'left')), (0, write(3, b'right')))) == ok
    assert run(get, right_get) == frame(b'\x00\x00\x03right') + frame(b'\x00\x00\x03left')
    print('After reopening, collection 0 contains right and collection 1 contains left.')
