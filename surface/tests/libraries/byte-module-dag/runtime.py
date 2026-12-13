"""Replay the independent byte answers before or after a dependency edit."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import byte_tape


def projects(root, edited=False):
    normal = json.loads((HERE / 'CASES.json').read_text())['normal']
    widths = {(r['family'], r['entry']): r['width'] for r in normal}
    rows = json.loads((HERE / 'tools/CASES.json').read_text())['runtime'] if edited else normal
    for family, name in [('diamond', 'diamond/source.vive'), ('sibling', 'sibling.vive')]:
        entries = {}
        for row in rows:
            if row['family'] != family:
                continue
            entry = row['entry']
            if entry not in entries:
                entries[entry] = byte_tape.Entry(entry, row['mutable'], widths[family, entry], [])
            if edited:
                words = row['words']
            else:
                words = row['expected']['words'] if row['expected']['ok'] else None
            entries[entry].cases.append(byte_tape.Case(
                row['id'], bytes(row['bytes']), tuple(row['inputs']),
                tuple(words) if words is not None else None, bytes(row['final_bytes'])))
        yield root / name, list(entries.values())


if __name__ == '__main__':
    byte_tape.main(projects(HERE))
