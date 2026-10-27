"""Resolve and safely retry a named batch after reopening its journal."""
from pathlib import Path
import subprocess
import sys
import tempfile


def frame(body):
    return bytes([len(body)]) + body


def run(*commands):
    result = subprocess.run([client, '--journal', journal], check=True,
                            input=b''.join(map(frame, commands)), stdout=subprocess.PIPE)
    return result.stdout


with tempfile.TemporaryDirectory() as directory:
    client = Path(sys.argv[1]).resolve()
    journal = Path(directory) / 'store'
    key = (418).to_bytes(2, 'big')
    status = b'\x01\x10' + key
    insert = b'\x01\x01\x00\x00' + frame(b'\x03first')
    batch = b'\x01\x0c\x01' + frame(b'\x00' + insert)
    submit = b'\x01\x0f' + key + batch
    ack = frame(b'\x00\x00' + key)
    assert run(status) == frame(b'\x00\x00\x00')
    assert run(submit) == ack
    assert run(status) == frame(b'\x00\x00\x01')
    newer = b'\x01\x07\x00\x00' + frame(b'\x03later')
    assert run(newer) == frame(b'\x00\x00')
    settled = journal.read_bytes()
    assert run(submit) == ack
    assert run(submit[:-1] + b'x') == frame(b'\x00\x12')
    assert run(b'\x01\x02\x00\x00') == frame(b'\x00\x00\x03later')
    assert journal.read_bytes() == settled
    print('Batch 418 committed once. The later edit survived its retry.')
