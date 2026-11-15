"""Check the two-chunk PNG policy against the original port and zlib."""
import argparse
import csv
import ctypes as c
import json
import os
from pathlib import Path
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import CORE, ROOT, pointer_export, run


def replay(out, lake, cc):
    with (HERE / 'chunks.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    byte, word = c.c_uint8, c.c_uint64
    port = out / 'port'
    port.mkdir()
    chunk = pointer_export(ROOT / 'ports/ffmpeg/png_file.vive', 'png_file_crc', 'vive_crc',
                           port, cc)
    chunk.restype = c.c_bool
    chunk.argtypes = [c.POINTER(byte), c.c_size_t, word, word]
    histories = []
    for row in rows:
        words = []
        for arm in ('left', 'right'):
            wire = bytes.fromhex(row[arm + '_wire'])
            stored = bytes.fromhex(row[arm + '_crc'])
            frame = wire + stored
            storage = (byte * len(frame)).from_buffer_copy(frame)
            stored_crc = int.from_bytes(stored, 'big')
            valid = bool(int(row[arm + '_valid']))
            from_port = chunk(storage, len(frame), 0, len(wire))
            if from_port != valid or (zlib.crc32(wire) == stored_crc) != valid:
                raise ValueError(f'{row["case"]}: {arm} CRC disagrees with port or zlib')
            words.extend((int.from_bytes(wire, 'little'), len(wire), stored_crc))
        tag, payload = row['launched'].split('(')
        histories.append((row['case'], words, [int(tag == 'Err'), int(payload[:-1])]))

    receiver = ROOT / 'surface/tests/collections/vector/Reference.lean'
    tape = [','.join(map(str, words)) + '/-1' for _, words, _ in histories]
    for mode in ('inline', 'shared'):
        directory = out / mode
        directory.mkdir()
        program = directory / 'source.vive'
        run([ROOT / 'surface/vive', 'emit-core-export', HERE / 'source.vive', '--entry', 'verify',
             '--calls', mode, '--output', program])
        run([CORE / '.lake/build/bin/vive', 'check', program])
        client = pointer_export(program, 'surface_export', 'vive_verify_pair', directory, cc)
        client.argtypes = [word] * 6 + [c.POINTER(word)] * 2
        client.restype = c.c_bool
        lines = run([lake, 'env', 'lean', '--run', receiver, program, *tape], CORE).splitlines()
        for (name, words, expected), line in zip(histories, lines, strict=True):
            tag, payload = word(), word()
            returned = client(*words, c.byref(tag), c.byref(payload))
            ref = json.loads(line)
            if not returned or [tag.value, payload.value] != expected or (
                    ref['status'], ref['words']) != ('returned', expected):
                raise ValueError(f'{name} ({mode}): native {returned, tag.value, payload.value}, Reference {ref}, expected {expected}')
    return dict(port_chunk_calls=2 * len(rows), histories_per_sequential_mode=len(rows),
                sequential_modes=['inline', 'shared'], concurrent_source_runs=0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', 'lake'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(replay(Path(directory), args.lake, args.cc)))
