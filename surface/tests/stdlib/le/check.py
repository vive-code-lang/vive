"""Replay frozen little-endian bytes through ordinary Source, Core and native C."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import byte_tape


def entries():
    data = json.loads((HERE / 'CASES.json').read_text())
    groups = {name: byte_tape.Entry(name, 'write' in name, 2, [])
              for name in ['read', 'write', 'window_read', 'window_write', 'read_be']}
    for row in data['fields']:
        wire = bytes.fromhex(row['wire'])
        width, value = len(wire), int(row['value_hex'], 16)
        source = wire + b'\xb5\x80'
        target = b'\xc7' * width + b'\xdc\x05'
        groups['read'].cases.extend([
            byte_tape.Case(row['id'], source, (width,), (0, value), source),
            byte_tape.Case(row['id']+'-short', wire[:-1], (width,), (1, 0), wire[:-1])])
        groups['write'].cases.extend([
            byte_tape.Case(row['id'], target, (width, value), (0, width), wire+target[width:]),
            byte_tape.Case(row['id']+'-short', target[:width-1], (width, value), (1, 0), target[:width-1])])
    for row in data['bounds']:
        groups[row['entry']].cases.append(byte_tape.Case(row['id'], bytes.fromhex(row['data']),
            tuple(row['inputs']), None if row['words'] is None else tuple(row['words']), bytes.fromhex(row['final'])))
    if sum(len(entry.cases) for entry in groups.values()) != 55:
        raise ValueError('frozen 55-history inventory')
    return list(groups.values())


if __name__ == '__main__':
    byte_tape.main([(HERE/'client.vive', entries())])
