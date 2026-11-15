"""Check the two-chunk PNG policy against the original port and zlib."""
import argparse
import csv
import ctypes as c
import errno
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from native_exports import CORE, ROOT, pointer_export, run


def application_result(text):
    name, value = text.split('(')
    return [int(name == 'Err'), int(value[:-1])]


def histories(out, cc):
    with (HERE / 'chunks.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    byte, word = c.c_uint8, c.c_uint64
    port = out / 'port'
    port.mkdir()
    chunk = pointer_export(ROOT / 'ports/ffmpeg/png_file.vive', 'png_file_crc', 'vive_crc',
                           port, cc)
    chunk.restype = c.c_bool
    chunk.argtypes = [c.POINTER(byte), c.c_size_t, word, word]
    cases = []
    for row in rows:
        words, valid_arms = [], []
        for arm in ('left', 'right'):
            wire = bytes.fromhex(row[arm + '_wire'])
            stored = bytes.fromhex(row[arm + '_crc'])
            frame = wire + stored
            storage = (byte * len(frame)).from_buffer_copy(frame)
            stored_crc = int.from_bytes(stored, 'big')
            valid = bool(int(row[arm + '_valid']))
            valid_arms.append(int(valid))
            from_port = chunk(storage, len(frame), 0, len(wire))
            if from_port != valid or (zlib.crc32(wire) == stored_crc) != valid:
                raise ValueError(f'{row["case"]}: {arm} CRC disagrees with port or zlib')
            words.extend((int.from_bytes(wire, 'little'), len(wire), stored_crc))
        mask = valid_arms[0] + 2 * valid_arms[1]
        cases.append((row['case'], words, application_result(row['launched']), mask,
                      application_result(row['refused'])))
    return cases


def replay(out, lake, cc):
    rows = histories(out, cc)
    word = c.c_uint64
    receiver = ROOT / 'surface/tests/collections/vector/Reference.lean'
    tape = [','.join(map(str, words)) + '/-1' for _, words, *_ in rows]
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
        for (name, words, expected, _, _), line in zip(rows, lines, strict=True):
            tag, payload = word(), word()
            returned = client(*words, c.byref(tag), c.byref(payload))
            ref = json.loads(line)
            if not returned or [tag.value, payload.value] != expected or (
                    ref['status'], ref['words']) != ('returned', expected):
                raise ValueError(f'{name} ({mode}): native {returned, tag.value, payload.value}, Reference {ref}, expected {expected}')
    return dict(port_chunk_calls=2 * len(rows), histories_per_sequential_mode=len(rows),
                sequential_modes=['inline', 'shared'], concurrent_source_runs=0)


def scoped(out, lake, cc):
    rows = histories(out, cc)
    actor = CORE / 'bench/concurrency'
    counts = {}
    for mode in ('inline', 'shared'):
        sdk = out / mode
        command = [ROOT / 'surface/vive', 'build-lib', HERE / 'source.vive', '--entry', 'verify_scoped',
                   '--calls', mode, '--output', sdk]
        subprocess.run(command, cwd=ROOT, env={**os.environ, 'CC': cc}, check=True,
                       stdout=subprocess.DEVNULL)
        caller = out / f'observe-{mode}'
        run([cc, '-std=c11', '-I', sdk, '-I', actor, HERE / 'scoped_host.c', actor / 'linux_launch_actor.c',
             '-L', sdk, '-lvive', f'-Wl,-rpath,{sdk}', '-pthread', '-Wl,--export-dynamic', '-ldl', '-o', caller])
        counts[mode] = {}
        for policy in ('launch', 'refuse'):
            for name, words, accepted, mask, refused in rows:
                observed = list(map(int, run([caller, policy, *map(str, words)]).split()))
                expected = ([0, mask, *accepted, 1, 1, 1, 1, 1, 0] if policy == 'launch' else
                            [1, 0, *refused, 1, 0, 0, 0, 0, errno.EAGAIN])
                if observed != expected:
                    raise ValueError(f'{name} ({mode}, {policy}): expected {expected}, observed {observed}')
            counts[mode][policy] = len(rows)
    return dict(port_chunk_calls=2 * len(rows), linux_sdk_calls=counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', 'lake'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--scoped-linux', action='store_true',
                        help='check actual launches and kernel refusals through the public Linux SDK')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        exercise = scoped if args.scoped_linux else replay
        print(json.dumps(exercise(Path(directory), args.lake, args.cc)))
