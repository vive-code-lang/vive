"""Signed payload contracts, active padding and explicit native exclusions."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

HERE = Path(__file__).resolve().parents[1] / 'numeric/signed/outcomes'


class SignedOutcomes(unittest.TestCase):
    def test_original_output_contracts_and_both_emitters(self):
        packet = json.loads((HERE / 'CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 10)
        checked = load(HERE / 'source.vive')
        for row in packet['cases']:
            with self.subTest(case=row['id']):
                kind = checked.functions[row['entry']].result
                width = 1 if isinstance(kind, str) else kind.width
                self.assertEqual(width, packet['layout'][row['result_kind']]['words'])
                for shared in (False, True):
                    core, mapping = emit_shared(checked, row['entry']) if shared else Emitter(checked).program_export(row['entry'])
                    self.assertTrue(mapping)
                    self.assertIn('return err', core)

    def test_named_api_preserves_active_payload_domains_and_tag_order(self):
        api = load(HERE / 'source.vive').api('named')
        self.assertEqual(api['sums'], {'signed_outcomes.Report': [
            ['Empty', []], ['Item', ['signed_outcomes.Negative']],
            ['Failure', ['signed_outcomes.Code', 'Bool']]]})
        self.assertEqual(api['domains']['signed_outcomes.Negative'], [-9, -2])
        self.assertEqual(api['domains']['signed_outcomes.Code'], [-3, 3])

    def test_private_inference_keeps_exact_outcome_and_record_payloads(self):
        checked = load(HERE / 'source.vive')
        self.assertEqual(str(checked.functions['save'].parameter_types[0].root().name),
                         'Result[signed_outcomes.S,signed_outcomes.Code]')
        self.assertEqual([str(p.root().name) for p in checked.functions['record_project'].parameter_types],
                         ['signed_outcomes.S', 'Bool'])

    def test_static_boundaries_and_record_producer_adoption(self):
        checked = load(HERE / 'source.vive')
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            if 'source_path' in row:
                self.assertEqual(row['id'], 'record-bearing-outcome-native-exclusion')
                self.assertEqual(row['expected_code'], 'S_ENTRY')  # Immutable pre-#425 forecast.
                for shared in (False, True):
                    core, mapping = (emit_shared(checked, row['entry']) if shared else
                                     Emitter(checked).program_export(row['entry']))
                    self.assertTrue(core); self.assertTrue(mapping)
                self.assertEqual(checked.api(row['entry'])['functions'][row['entry']]['native_words']['result_words'], 3)
            else:
                with tempfile.TemporaryDirectory() as temporary:
                    path = Path(temporary) / 'source.vive'; path.write_text(row['source'])
                    if row['id'] == 'signed-outcome-count-mixture':
                        load(path)  # #422 Source-only adoption; frozen forecast stays historical.
                    else:
                        with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                            load(path)
                        self.assertEqual(caught.exception.code, row['expected_code'])

    def test_separate_input_contract_and_four_frozen_wire_histories(self):
        packet = json.loads((HERE / 'inputs/CASES.json').read_text())
        self.assertEqual(len(packet['cases']), 4)
        checked = load(HERE / 'inputs/source.vive')
        api = checked.api('accept')
        self.assertEqual(api['functions'], {'accept': {
            'parameters': [['value', 'Report']], 'result': 'S'}})
        self.assertEqual(api['sums']['Report'], [
            ['Empty', []], ['Item', ['Negative']], ['Failure', ['Code', 'Bool']]])
        Emitter(checked).program_export('accept'); emit_shared(checked, 'accept')


if __name__ == '__main__':
    unittest.main()
