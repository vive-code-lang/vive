"""Static propagation contracts; execution expectations live independently."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.frontend import Checked, Diagnostic, Emitter
from compiler.shared import emit_shared

HERE = Path(__file__).parents[1] / 'propagation'


class ResultPropagation(unittest.TestCase):
    def test_frozen_rejections(self):
        for case in json.loads((HERE / 'rejected.json').read_text())['cases']:
            with self.subTest(case=case['name']), self.assertRaises(Diagnostic) as caught:
                Checked(case['source'])
            self.assertEqual(caught.exception.code, case['code'])

    def test_named_sums_are_not_structural_results(self):
        prefix = 'module x; domain N=0..9; sum S { Ok(N), Err(N) } '
        for source in (
            'f()->S{return Err(0);} pub p()->Result[N,N]{return Ok(f()?);}',
            'f()->Result[N,N]{return Err(0);} pub p()->S{return Ok(f()?);}',
        ):
            with self.subTest(source=source), self.assertRaises(Diagnostic) as caught:
                Checked(prefix + source)
            self.assertEqual(caught.exception.code, 'S_RESULT')

    def test_whole_fixture_checks_and_emits_both_strategies(self):
        checked = Checked((HERE / 'program.vive').read_text())
        for fn in checked.functions.values():
            if fn.public and fn.name != 'scalar':
                with self.subTest(entry=fn.name):
                    Emitter(checked).program_export(fn.name)
                    emit_shared(checked, fn.name)


if __name__ == '__main__':
    unittest.main()
