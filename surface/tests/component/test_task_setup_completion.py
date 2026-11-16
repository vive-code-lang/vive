"""Ordinary pure setup can finish before a child exists."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/setup-completion'


class TaskSetupCompletion(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET/'source.vive').read_text()

    def test_independent_early_result_and_propagation_paths_lower(self):
        model = check(self.source)
        self.assertEqual(model.api('run')['functions']['run']['effects'], ['spawn'])
        for emit in (lambda: export(model, 'run'),
                     lambda: export(model, 'run', calls="shared")):
            core, _ = emit()
            self.assertEqual(sum(x.strip().startswith('parallel ') for x in core.splitlines()), 1)

    def test_frozen_nominal_error_and_public_authority_refusals(self):
        for case in json.loads((PACKET/'CASES.json').read_text())['static_controls']:
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                check(source)

    def test_setup_helpers_remain_pure_on_functions_with_early_paths(self):
        source = self.source.replace('checked_setup(value:Work,policy:Mode)->Result[Work,Launch] {',
                                    'checked_setup(value:Work,policy:Mode)->Result[Work,Launch] !{spawn} {')
        with self.assertRaises(Diagnostic) as caught:
            check(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_historical_setup_propagation_selector_is_promoted(self):
        old = PACKET.parent/'outcome-captures'
        selector = next(x for x in json.loads((old/'CASES.json').read_text())['static_controls']
                        if x['id']=='prelude-propagation-remains-excluded')
        source = (old/'source.vive').read_text().replace(selector['old'], selector['new']) + selector['append']
        self.assertIn('parallel ', export(check(source), 'run', calls="shared")[0])
