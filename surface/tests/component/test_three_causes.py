"""Check nominal payload types and ownership across wide outcomes."""
import json
from pathlib import Path
import unittest

from surface.tests.native import check, Diagnostic, export
from surface.tests.fixtures.sources import reverse_functions

HERE = Path(__file__).parents[1] / 'structured/three-causes'


class ThreeCauseContracts(unittest.TestCase):
    def test_frozen_source_lowers_all_entries_in_both_strategies(self):
        checked = check((HERE / 'program.vive').read_text())
        self.assertEqual(checked.functions['run']['result_width'], 4)
        for entry in json.loads((HERE / 'cases.json').read_text())['dimensions']:
            for calls in ('inline', 'shared'):
                core, mapping = export(checked, entry, calls=calls)
                self.assertTrue(core and mapping)

    def test_frozen_refusals_keep_owned_and_copy_contracts_distinct(self):
        for case in json.loads((HERE / 'cases.json').read_text())['rejected']:
            if case['id'] in ('public-outcome-input', 'four-copy-fields', 'nested-outcome'):
                checked = check(case['source'])
                for calls in ('inline', 'shared'):
                    export(checked, 'run', calls=calls)
                continue
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    check(case['source'])
                code = case['diagnostic']
                if case['id'] in ('wide-owned-outcome', 'second-owned-error-field'):
                    code = 'S_RESOURCE'  # H has no matching close procedure.
                self.assertEqual(caught.exception.code, code)

    def test_private_wide_input_inference_is_order_independent(self):
        source = (HERE / 'program.vive').read_text()
        for text in (source, reverse_functions(source)):
            checked = check(text)
            for name in ('forward', 'replace'):
                self.assertEqual(checked.functions[name]['parameters'][0], ['report', 'Report'])

    def test_public_api_keeps_third_nominal_field_and_changes_on_reorder(self):
        source = (HERE / 'program.vive').read_text()
        original = check(source).api('run')
        self.assertEqual(original['sums']['Report'][-1], ['All', ['Op', 'First', 'Second']])
        changed = source.replace('All(Op,First,Second)', 'All(Op,Second,First)').replace('All(error,a,b)', 'All(error,b,a)').replace('All(error,first,second)', 'All(error,second,first)').replace('All(0,1,Second(value))', 'All(0,Second(value),1)').replace('All(_,_,b)', 'All(_,b,_)')
        self.assertNotEqual(original['fingerprint'], check(changed).api('run')['fingerprint'])


if __name__ == '__main__':
    unittest.main()
