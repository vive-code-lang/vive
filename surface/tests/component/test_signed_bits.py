"""Independent signed bitwise boundaries over existing word operations."""
import json
from pathlib import Path
import unittest
from surface.tests.native import return_fact, Diagnostic, check, export

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/bits'


class SignedBits(unittest.TestCase):
    def test_ten_original_histories_and_both_emitter_maps(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        self.assertEqual(len(cases), 10)
        checked = check((HERE / 'source.vive').read_text())
        for entry in dict.fromkeys(c['entry'] for c in cases):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = export(checked, entry, calls="shared") if shared else export(checked, entry)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
        self.assertEqual(checked.api('bit_and')['domains'], {'I': ['-9223372036854775808', '9223372036854775807']})

    def test_two_independent_carrier_literal_refusals(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                check(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])

    def test_constant_signed_results_and_nominal_failure(self):
        for expression, expected in [('-7&3', 1), ('-7|2', -5), ('-7^3', -6), ('-7&-1', -7)]:
            checked = check('module t; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return ' + expression + ';}')
            self.assertEqual(int(return_fact(checked, 'run')['constant']), expected)
        with self.assertRaises(Diagnostic) as caught:
            check('module t; domain Negative=-9..-2; pub run()->Negative{return -3|2;}')
        self.assertEqual(caught.exception.code, 'S_CONSTANT')


if __name__ == '__main__':
    unittest.main()
