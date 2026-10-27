"""Retire a populated slot, reopen its journal, and read it beside a new live row."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def insert(handle, text):
    return bytes([1, 1, handle, 0]) + frame(b'\x03' + text.encode())


with tempfile.TemporaryDirectory() as work:
    exe = Path(sys.argv[1]).resolve()
    journal = Path(work) / 'typed'

    def run(*commands):
        result = subprocess.run([exe, '--journal', journal], input=b''.join(map(frame, commands)),
                                stdout=subprocess.PIPE, check=True)
        return result.stdout

    ok = frame(b'\0\0')
    assert run(insert(0, 'before'), bytes([1,14,0]), insert(1, 'after')) == ok * 3
    assert run(insert(0, 'replacement')) == frame(b'\0\x08')
    assert run(bytes([1,2,0,0])) == frame(b'\0\x07')
    read = bytes([1,13,0,0,0,0])
    assert run(read) == frame(b'\0\0\x02' + bytes([0,1]) + frame(b'\x03before')
                             + bytes([1,0]) + frame(b'\x03after'))
    print('Retired slot 0 holds before. Live slot 1 holds after.')
