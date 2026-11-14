"""Independent signed divmod semantics and preserved unsigned controls."""
import json
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/divmod'


class SignedDivmod(unittest.TestCase):
    def test_original_packet_and_both_emitter_maps(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 15)
        checked = Checked((HERE / 'source.vive').read_text())
        for entry in ('quotient', 'remainder', 'zero_quotient', 'zero_remainder', 'negative_quotient', 'negative_remainder'):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    text, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1 <= row['core_line'] <= len(text.splitlines()) for row in mapping))
        self.assertEqual(checked.api('quotient')['domains'], {'I': ['-9223372036854775808', '9223372036854775807']})

    def test_constant_rounding_and_remainder_follow_manual_sign_table(self):
        for expression, expected in [('-7/3', -2), ('7/(-3)', -2), ('-7/(-3)', 2),
                                     ('-7%3', -1), ('7%(-3)', 1), ('-7%(-3)', -1),
                                     ('-9223372036854775808%(-1)', 0)]:
            source = 'module t; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return ' + expression + ';}'
            checked = Checked(source)
            self.assertEqual(checked.functions['run'].body[0].children[0].constant, expected)
        with self.assertRaises(Diagnostic) as caught:
            Checked('module t; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return -9223372036854775808/(-1);}')
        self.assertEqual(caught.exception.code, 'S_CONSTANT')

    def test_two_static_zero_refusals_remain_distinct_from_runtime_traps(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                Checked(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])
        # Dynamic-left literal-zero entries remain source-admitted.
        checked = Checked((HERE / 'source.vive').read_text())
        self.assertEqual(checked.functions['zero_quotient'].result, 'I')
        self.assertEqual(checked.functions['zero_remainder'].result, 'I')


if __name__ == '__main__':
    unittest.main()
