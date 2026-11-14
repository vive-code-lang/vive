"""Independent signed shift semantics and unchanged count boundaries."""
import json
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/shifts'


class SignedShifts(unittest.TestCase):
    def test_fourteen_histories_and_both_emitter_maps(self):
        cases = json.loads((HERE / 'CASES.json').read_text())['cases']
        self.assertEqual(len(cases), 14)
        checked = Checked((HERE / 'source.vive').read_text())
        for entry in dict.fromkeys(c['entry'] for c in cases):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
        self.assertEqual(checked.api('unsigned_data')['functions']['unsigned_data'],
                         dict(parameters=[['a', 'U'], ['c', 'I']], result='U'))

    def test_two_independent_negative_count_refusals(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                Checked(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])

    def test_signed_constants_match_math_and_keep_intermediate_failures(self):
        for expression, expected in [('-7>>1', -4), ('-1<<63', -(1 << 63)), ('0<<63', 0),
                                     ('-9223372036854775808>>63', -1)]:
            checked = Checked('module t; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return ' + expression + ';}')
            self.assertEqual(checked.functions['run'].body[0].children[0].constant, expected)
        for expression in ('1<<63', '(-9223372036854775808<<1)>>1', '0>>64'):
            with self.subTest(expression=expression), self.assertRaises(Diagnostic) as caught:
                Checked('module t; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return ' + expression + ';}')
            self.assertEqual(caught.exception.code, 'S_CONSTANT')


if __name__ == '__main__':
    unittest.main()
