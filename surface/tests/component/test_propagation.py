"""Static propagation contracts; execution expectations live independently."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export

HERE = Path(__file__).parents[1] / 'propagation'


class ResultPropagation(unittest.TestCase):
    def test_frozen_rejections(self):
        for case in json.loads((HERE / 'rejected.json').read_text())['cases']:
            with self.subTest(case=case['name']), self.assertRaises(Diagnostic) as caught:
                check(case['source'])
            self.assertEqual(caught.exception.code, case['code'])

    def test_named_sums_are_not_structural_results(self):
        prefix = 'module x; domain N=0..9; sum S { Ok(N), Err(N) } '
        for source in (
            'f()->S{return Err(0);} pub p()->Result[N,N]{return Ok(f()?);}',
            'f()->Result[N,N]{return Err(0);} pub p()->S{return Ok(f()?);}',
        ):
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                check(prefix + source)
            self.assertEqual(caught.exception.code, 'S_RESULT')

    def test_whole_fixture_checks_and_emits_both_strategies(self):
        checked = check((HERE / 'program.vive').read_text())
        for name, fn in checked.functions.items():
            if fn['public'] and name != 'scalar':
                with self.subTest(entry=name):
                    export(checked, name)
                    export(checked, name, calls="shared")


if __name__ == '__main__':
    unittest.main()
