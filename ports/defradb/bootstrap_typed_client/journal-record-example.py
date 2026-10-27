"""Read the ordered V2 records, then try two damaged journals against the actual typed client."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zlib


def frame(body):
    return bytes([len(body)]) + body


def write(op, value):
    field = b'\x01' + value.to_bytes(8, 'big', signed=True)
    return bytes([1, op, 0, 0]) + frame(field)


client = Path(sys.argv[1]).resolve()
header = b'VIVE-TYPED-JOURNAL 2\n'
with tempfile.TemporaryDirectory() as work:
    journal = Path(work) / 'typed'
    commands = [write(1, 10), write(7, 20), write(7, 30)]
    result = subprocess.run([client, '--journal', journal], input=b''.join(map(frame, commands)),
                            capture_output=True, check=True)
    assert result.stdout == frame(b'\0\0') * len(commands)
    original = journal.read_bytes()
    rows = []
    for position, body in enumerate(commands):
        prefix = struct.pack('>H', position) + frame(body).ljust(256, b'\0')
        rows.append(prefix + struct.pack('>I', zlib.crc32(prefix)))
    assert original == header + b''.join(rows)

    changed = bytearray(rows[2])
    changed[2 + len(commands[2])] ^= 1
    for bad in ([rows[0], rows[2], rows[1]], [*rows[:2], changed]):
        damaged = header + b''.join(bad) + b'partial'
        journal.write_bytes(damaged)
        refused = subprocess.run([client, '--journal', journal], input=frame(bytes([1, 2, 0, 0])),
                                 capture_output=True)
        assert refused.returncode == 1 and not refused.stdout and journal.read_bytes() == damaged
print('The journal retained the refused reordered and byte-corrupted files, including their tails.')
