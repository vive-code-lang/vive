"""Replay mutable byte cases through the installed standard library."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from surface.tests.cross_layer import byte_tape


def entries():
    rows = json.loads((HERE/'CASES.json').read_text())['normal']
    groups = {}
    for row in rows:
        name = row['entry']
        entry = groups.setdefault(name, byte_tape.Entry(name, True, 1, []))
        result = row['expected']
        words = tuple(result['words']) if result['ok'] else None
        entry.cases.append(byte_tape.Case(row['id'], bytes(row['bytes']), tuple(row['inputs']),
                                         words, bytes(row['final_bytes'])))
    for size in (8, 9, 15, 21, 29):
        view = bytes(range(size))
        groups['window_reverse'].cases.append(byte_tape.Case(
            f'reverse-{size}', b'[' + view + b']', (1, 1 + size),
            (size,), b'[' + view[::-1] + b']'))
    return list(groups.values())


if __name__ == '__main__':
    byte_tape.main([(HERE/'client.vive', entries())])
