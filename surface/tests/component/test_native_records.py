"""Call public products using the independent record layout and word tape."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).parents[1] / 'records/native'


class NativeRecords(unittest.TestCase):
    def test_manual_layout_and_domain_checks(self):
        layout = json.loads((HERE / 'LAYOUT.json').read_text())

        def value(kind, words):
            if kind in layout['records']:
                return {key: value(t, words) for key, t in layout['records'][kind]}
            x = next(words)
            return bool(x) if kind == 'Bool' and x in (0, 1) else x

        for row in json.loads((HERE / 'CASES.json').read_text())['cases']:
            name = row['entry']
            decl = layout['entries'][name]
            words = iter(row['flat_inputs'])
            inputs = [value(kind, words) for _, kind in decl['parameters']]
            expected = row['expected']
            with self.subTest(case=row['id']):
                args = dict(path=HERE / 'products.vive', entry=name, inputs=inputs)
                if expected['status'] == 'trap':
                    if name in ('make', 'late'):
                        # Valid inputs, failed narrowing during construction.
                        self.assertEqual(request('run', **args)['observation'], {'status': 'err', 'result': None})
                    else:
                        with self.assertRaises(Diagnostic) as error:
                            request('run', **args)
                        self.assertEqual(error.exception.code, 'S_INPUT')
                else:
                    result = value(decl['result'], iter(expected['flat_result']))
                    self.assertEqual(request('run', **args)['observation'], {'status': 'ok', 'result': result})

    def test_same_shape_in_different_modules_is_still_nominal(self):
        source = '''import "model.vive" as m
pub record Pair left:m.Count ready:bool derive copy forget
pub fn cast(value:Pair):m.Pair => value
'''
        with self.assertRaisesRegex(Diagnostic, 'Pair'):
            request('check', path=HERE / 'peer.vive', source=source)
