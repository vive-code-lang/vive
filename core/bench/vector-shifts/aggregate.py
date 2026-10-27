"""Exercise nested owner, buffer and sparse descriptors through indexed exchanges."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / '.lake/build/bin/nativeC'
MASK = 2**64 - 1


def expected(kind, index, other):
    items, held = [1, 2, 3], None if kind == 2 else 4
    accepted = index < 3 and (kind in (0, 2) or other < 3)
    if accepted:
        if kind == 0:
            items[index], held = held, items[index]
        elif kind == 1:
            items[index], items[other] = items[other], items[index]
        else:
            held = items.pop(index)
    attempts = 1  # Outer buffer, then each record's owners and backing stores.
    owners = {}
    for id_ in range(1, 4 if kind == 2 else 5):
        head = (attempts, 16, id_)
        attempts += 2  # Head allocation and dense backing.
        dense = []
        for pos in range(id_):
            dense.append((attempts, 16, id_ * 100 + pos))
            attempts += 1
        attempts += 1  # Sparse backing.
        sparse = []
        for pos in range(1 + id_ % 2):
            sparse.append((attempts, 16, id_ * 1000 + pos))
            attempts += 1
        owners[id_] = head, dense, sparse
    h, events = int(accepted), []

    def word(value):
        nonlocal h
        h = (h * 257 + value) & MASK

    def owner(event):
        word(event[2])
        word(event[2] ^ 90)
        events.append(event)

    for id_ in [*([held] if held is not None else []), *reversed(items)]:
        head, dense, sparse = owners[id_]
        word(id_)
        owner(head)
        word(id_)
        word(id_ + 1)
        for event in reversed(dense):
            owner(event)
        word(len(sparse))
        word(id_ + 2)
        for event in sparse:
            owner(event)
    return h, attempts, events


def main(sanitize):
    indices = (0, 1, 2, 3, MASK)
    cases = [(0, i, 0) for i in indices] + [(1, i, j) for i, j in product(indices, repeat=2)]
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        (tmp/'unit.c').write_bytes(subprocess.check_output(
            [NATIVE, 'export', HERE/'aggregate.vive', 'aggregate', 'vive_aggregate']))
        flags = ['-fsanitize=address,undefined', '-fno-omit-frame-pointer'] if sanitize else []
        exe = tmp/'aggregate'
        subprocess.run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE/'runtime',
                        '-I', tmp, HERE/'aggregate.c', '-o', exe], check=True)
        data = ''.join(f'{kind} {index} {other}\n' for kind, index, other in cases)
        rows = subprocess.check_output([exe], input=data, text=True).splitlines()
        for args, row in zip(cases, rows, strict=True):
            digest, attempts, events = expected(*args)
            fields = row.split()
            assert list(map(int, fields[:3])) == [1, digest, attempts], (args, row)
            assert [tuple(map(int, event.split(','))) for event in fields[3:]] == events, (args, row, events)
            reference = json.loads(subprocess.check_output(
                [NATIVE, 'reference', HERE/'aggregate.vive', 'aggregate', *map(str, args)]))
            assert reference == {'status': 'ok', 'result': digest}, (args, reference, digest)
    print(f'{len(cases)} nested aggregate descriptor exchanges, disposal traces and reference cases passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize', action='store_true')
    main(parser.parse_args().sanitize)
