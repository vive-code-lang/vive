"""Terminal cleanup has projected behavior, not raw-frame/fuel equivalence."""
import importlib
import json
from pathlib import Path
import unittest
from slot_budget_evidence import validate_peer

ROOT = Path(__file__).resolve().parents[2]
REPORTS = ROOT / 'docs/research/results/terminal-scalar-drops'
resources = importlib.import_module('surface.tests.resources.failure-scope.evidence')
observers = importlib.import_module('surface.tests.temporary-words.terminal-drops.observers.check')


def read(name):
    return json.loads((REPORTS / (name + '.json')).read_text())


class TerminalScalarEvidence(unittest.TestCase):
    def test_complete_runtime_and_observer_receipts(self):
        for name in ('resources', 'neighbors'): resources.validate_terminal(read(name))
        validate_peer(read('peer'), modes=('terminal',))
        observers.validate(read('observers'))

    def test_terminal_receipts_cannot_pass_as_other_modes(self):
        for checker in (resources.validate_normal, resources.validate_temporary, resources.validate_lazy):
            with self.assertRaises(AssertionError): checker(read('resources'))
        with self.assertRaises(AssertionError): validate_peer(read('peer'))
        data = read('resources'); data['omit_scratch_drops'] = False
        with self.assertRaises(AssertionError): resources.validate_terminal(data)

    def test_cleanup_or_returned_values_cannot_be_changed(self):
        data = read('resources'); data['runs'].pop()
        with self.assertRaises(AssertionError): resources.validate_terminal(data)
        data = read('peer')
        row = next(r for r in data['commands'] if r['label'] == 'discarded-inline-terminal-reference')
        row['stdout'] = row['stdout'].replace(',C11', '', 1)
        with self.assertRaises(AssertionError): validate_peer(data, modes=('terminal',))

    def test_frame_and_fuel_differences_must_remain_visible(self):
        for defect in ('frame', 'fuel'):
            data = read('observers'); row = data['commands'][-1]
            if defect == 'frame': row['stdout'] = row['stdout'].replace('[0, 9, 73]', '[0, 9, _]')
            else: row['stdout'] = row['stdout'].replace('fuel=(some 5)', 'fuel=(some 4)', 1)
            with self.subTest(defect=defect), self.assertRaises(AssertionError): observers.validate(data)
