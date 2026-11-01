"""Frozen copyable third-field contracts; owned outcomes keep their old limit."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.frontend import Checked, Diagnostic, Emitter
from compiler.shared import emit_shared
from component.test_outcome_inference import reverse_functions

HERE = Path(__file__).parents[1] / 'structured/three-causes'


class ThreeCauseContracts(unittest.TestCase):
    def test_frozen_source_lowers_all_entries_in_both_strategies(self):
        checked = Checked((HERE / 'program.vive').read_text())
        self.assertEqual(checked.sums['Report'].width, 4)
        for entry in json.loads((HERE / 'cases.json').read_text())['dimensions']:
            Emitter(checked).program_export(entry)
            emit_shared(checked, entry)

    def test_frozen_refusals_keep_owned_and_copy_contracts_distinct(self):
        for case in json.loads((HERE / 'cases.json').read_text())['rejected']:
            if case['id'] == 'public-outcome-input':
                # Kept in the old record; public-outcomes/promotions.json adds
                # independent boundary observations for this exact source.
                checked = Checked(case['source'])
                Emitter(checked).program_export('run'); emit_shared(checked, 'run')
                continue
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                Checked(case['source'])
            self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_private_wide_input_inference_is_order_independent(self):
        source = (HERE / 'program.vive').read_text()
        for text in (source, reverse_functions(source)):
            checked = Checked(text)
            for name in ('forward', 'replace'):
                self.assertEqual(checked.functions[name].parameter_types[0].root().name, checked.sums['Report'])

    def test_public_api_keeps_third_nominal_field_and_changes_on_reorder(self):
        source = (HERE / 'program.vive').read_text()
        original = Checked(source).api('run')
        self.assertEqual(original['sums']['Report'][-1], ['All', ['Op', 'First', 'Second']])
        changed = source.replace('All(Op,First,Second)', 'All(Op,Second,First)').replace('All(error,a,b)', 'All(error,b,a)').replace('All(error,first,second)', 'All(error,second,first)').replace('All(0,1,Second(value))', 'All(0,Second(value),1)').replace('All(_,_,b)', 'All(_,b,_)')
        self.assertNotEqual(original['fingerprint'], Checked(changed).api('run')['fingerprint'])


if __name__ == '__main__':
    unittest.main()
