"""Replay frozen UTF-8 answers and separate controls with substituted providers."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer import byte_tape, view_clients


def entries():
    frozen = json.loads((HERE / 'CASES.json').read_text())
    def case(row, *, boolean=False):
        data = bytes.fromhex(row['data'])
        words = row['words']
        if boolean:
            words = [int(words[0] == 0)]
        return byte_tape.Case(row['id'], data, tuple(row.get('inputs', [])),
                              None if words is None else tuple(words), data)

    return [byte_tape.Entry('validate', False, 3, [case(row) for row in frozen['validation']]),
            byte_tape.Entry('window', False, 3, [case(row) for row in frozen['windows']]),
            byte_tape.Entry('valid', False, 1, [case(row, boolean=True) for row in frozen['validation']])]


def check(project, selected, work, *, lake, cc, report):
    byte_tape.check(project, selected, work, lake=lake, cc=cc, report=report)
    report['controls'] = []
    controls = json.loads((HERE / 'controls/CASES.json').read_text())['controls']
    for index, row in enumerate(controls):
        out = work / f'control-{index}'
        out.mkdir()
        unit = out/'selected.vive'
        name = row['entry']
        view_clients.run([ROOT/'vive', 'emit-core-export', HERE/'source.vive', '--entry', name,
                          '--core-library', HERE/'controls'/row['provider'], '--output', unit])
        data = bytes.fromhex(row['data'])
        # Observe the faulty length, then compare it to the unchanged empty-input answer.
        wrong_length = row['provider'] == 'wrong-length.vive'
        words = [0, 1, 0] if wrong_length else row['words']
        case = byte_tape.Case(row['provider'], data, (), None if words is None else tuple(words), data)
        entry = byte_tape.Entry(name, False, 1 if name == 'valid' else 3, [case])
        receipt = dict(frozen=row, reference=[], native=[])
        report['controls'].append(receipt)
        byte_tape.check(unit, [entry], out, lake=lake, cc=cc, report=receipt)
        if wrong_length:
            actual = [r['observed']['words'] for r in receipt['reference']]
            actual.extend(r['raw_outputs'] for r in receipt['native'])
            if row['words'] in actual:
                raise ValueError('incorrect length went undetected')
            receipt['detected_mismatches'] = len(actual)
    print(f"{len(controls)} separate provider controls passed.")


if __name__ == '__main__':
    view_clients.main(check, [(HERE/'modules/client.vive', entries())])
