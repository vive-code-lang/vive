"""Ordinary std.words traversal and 24 independently frozen literal histories."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import word_tape


def entries():
    rows = json.loads((HERE/'CASES.json').read_text())['cases']
    if len(rows) != 24:
        raise ValueError('24 frozen independent literal histories')
    return [word_tape.Entry(name, 2 if name.endswith('find') else 1,
            [row for row in rows if row['entry'] == name])
            for name in dict.fromkeys(row['entry'] for row in rows)]


if __name__ == '__main__':
    word_tape.main(HERE/'client.vive', entries())
