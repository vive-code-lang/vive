"""Ordinary std.search reuse and eight independently frozen word-window histories."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import word_tape


def entries():
    packet = json.loads((HERE/'CASES.json').read_text())
    pin = packet['reused_packet']
    raw = subprocess.check_output(['git', 'show', pin['blob']], cwd=ROOT)
    rows = json.loads(raw)['normal']
    if len(rows) != 16:
        raise ValueError('original sixteen literal histories')
    result = []
    for name, index in [('bounds', None), ('lower', 1), ('upper', 2)]:
        cases = [dict(id=row['id'], backing=row['backing'], begin=row['begin'], end=row['end'],
            inputs=row['inputs'], words=row['expected']['words'] if index is None else [row['expected']['words'][index]])
            for row in rows]
        result.append(word_tape.Entry(name, 3 if index is None else 1, cases))
    result.append(word_tape.Entry('window', 3, packet['windows']))
    return result


if __name__ == '__main__':
    word_tape.main(HERE/'client.vive', entries())
