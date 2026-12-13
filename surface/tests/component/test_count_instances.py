"""The explicit word-vector instance survives declines and scalar checks."""
import json
import unittest

from surface.tests.fixtures.counted_collection import HERE, stage
from surface.tests.fixtures.packages import workspace
from surface.tests.fixtures.word_resources import word_rows

FILL = (HERE / 'ascending.vive').read_text().replace('../typed/', '')


def bodies():
    checked = FILL.replace('    value :=', '    narrow := Small(seed)\n    value :=')
    return {
        'A01': checked,
        'A02': checked,
        'A03': FILL.replace('    value :=', '    limit = 0\n    value :='),
        'A04': FILL.replace('      break', '      break\n    narrow := Small(value)'),
        'A05': FILL.replace('      break', '      narrow := Small(value)\n      break'),
        'A06': FILL,
        'A07': FILL.replace('    value :=', '''    if i == 0
      numbers:b.Count := 0
      saved := numbers
    value :='''),
    }


class CountInstances(unittest.TestCase):
    def test_growth_denial_overflow_and_guarded_cleanup(self):
        original = json.loads((HERE.parent / 'vector/cases.json').read_text())['cases']
        packet = json.loads((HERE / 'cases.json').read_text())
        selections = bodies()
        groups = {FILL: original}
        for row in packet['accepted']:
            groups.setdefault(selections[row['id'][:3]], []).append(row)
        with workspace() as work:
            path = stage(work, 'imported')
            for source, rows in groups.items():
                (work / 'policy.vive').write_text(source)
                for row, ref, native in word_rows(path, rows, 'observe'):
                    with self.subTest(case=row['id']):
                        expected = row['expected']
                        self.assertEqual({k: native[k] for k in expected}, expected)
                        self.assertEqual(native['raw_words'], expected['words'] or packet['abi']['trap_sentinels'])
                        self.assertEqual(ref, {
                            'status': expected['status'], 'words': expected['words'],
                            'allocation_attempts': expected['allocation_attempts'],
                            'elements_held': 0, 'fault': None,
                        })
