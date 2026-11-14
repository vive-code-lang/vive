"""Independent checked signed product packet; actual native gate is separate."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/product'


class SignedProduct(unittest.TestCase):
    def test_original_packet_and_closed_api(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 11)
        checked = Checked((HERE / 'source.vive').read_text())
        self.assertEqual(checked.api('product')['domains'], {'I': ['-9223372036854775808', '9223372036854775807']})
        self.assertEqual(checked.api('negative')['functions']['negative'],
                         dict(parameters=[['x', 'Negative']], result='Negative'))

    def test_both_emitter_maps_cover_all_four_entries(self):
        checked = Checked((HERE / 'source.vive').read_text())
        for entry in ('product', 'zero_after', 'bounded', 'negative'):
            for shared in (False, True):
                with self.subTest(entry=entry, shared=shared):
                    core, mapping = emit_shared(checked, entry) if shared else Emitter(checked).program_export(entry)
                    self.assertTrue(mapping)
                    self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))

    def test_two_independent_carrier_literals_remain_refused(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                Checked(row['source'])
            self.assertEqual(caught.exception.code, row['expected_code'])

    def test_constant_intermediate_failures_remain_checked(self):
        for expression in ('(-9223372036854775808)*(-1)', '(9223372036854775807*2)*0'):
            source = 'module bad; domain I=-9223372036854775808..9223372036854775807; pub run()->I{return ' + expression + ';}'
            with self.subTest(expression=expression), self.assertRaises(Diagnostic) as caught:
                Checked(source)
            self.assertEqual(caught.exception.code, 'S_CONSTANT')


if __name__ == '__main__':
    unittest.main()
