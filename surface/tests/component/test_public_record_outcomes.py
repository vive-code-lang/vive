"""Import and return a record-bearing Result or a named variant."""
import json
from pathlib import Path
import unittest

from surface.tests.fixtures.packages import workspace
from surface.tests.numeric.exports import check_exports, workers
from surface.tests.records.checked import replay
from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / 'records/outcomes/public'
CLIENT = HERE / 'observe.vive'


class PublicRecordOutcomes(unittest.TestCase):
    def test_imported_values_preserve_all_cases(self):
        replay(self, CLIENT, {'CASES.json': {
            'P01-public-result-source-contract': 'result',
            'P02-public-named-source-contract': 'named',
        }})

    def test_scalar_projection_preserves_zero_error_and_refusal(self):
        cases = json.loads((HERE / 'informed/CASES.json').read_text())['behaviors']
        with workspace() as work:
            lib = workers(work, CLIENT, ['scalars'])
            for row in cases:
                with self.subTest(row=row['id']):
                    n, flag = row['inputs']
                    args = [n, bool(flag)]
                    actual = request('run', path=CLIENT, entry='bridge', inputs=args)
                    words = row['expected']['value']
                    if words:
                        tag, value = words
                        result = dict(tag=['Ok', 'Err'][tag], payload=[value])
                        expected = dict(status='ok', result=result)
                    else:
                        expected = dict(status='err', result=None)
                    self.assertEqual(actual['observation'], expected)
                    check_exports(self, lib, 'scalars', args, words or [], width=2)

    def test_identical_shape_does_not_change_origin(self):
        cases = {
            'Different': '''pub record Different left:Count ready:bool derive copy forget
pub fn copy(x:Result<Different,Code>):Result<Pair,Code> => m.keep(x)?
''',
            'Again': '''pub domain Again = 0
pub fn copy(x:Result<Pair,Again>):Result<Pair,Code> => m.keep(x)?
''',
            'Other': '''pub variant Other = Have row:Pair | Refused code:Code | Empty | Legacy item:Count ready:bool code:Code derive copy forget
pub fn copy(n:Wide):Other => m.choose(n, true)?
''',
        }
        for name, body in cases.items():
            source = 'import "messages.vive" as m (Pair, Count, Wide, Result, Code)\n' + body
            with self.subTest(name=name), self.assertRaisesRegex(Diagnostic, name):
                request('check', path=CLIENT, source=source)
