"""Invalid Core signatures cannot count as admitted Source neighbor controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_normal_declarations_evidence as evidence

REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission/normal-declarations.json'


class NormalByteDeclarations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_complete_actual_core_and_source_refusal_layers(self):
        evidence.validate(deepcopy(self.original))

    def test_missing_commands_interfaces_or_cases_are_rejected(self):
        for field in ('commands', 'interfaces', 'cases'):
            data = deepcopy(self.original);data[field].pop()
            with self.subTest(field=field), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_core_failure_cannot_be_relabelled_as_source_binding_failure(self):
        data = deepcopy(self.original)
        next(c for c in data['cases'] if c['id'] == 'loan-root')['refusal_layer'] = 'Source binding'
        with self.assertRaises(AssertionError):evidence.validate(data)
        data = deepcopy(self.original)
        next(c for c in data['commands'] if c['label'] == 'loan-root-provider-check')['exit_code'] = 0
        with self.assertRaises(AssertionError):evidence.validate(data)

    def test_source_permissions_and_repair_inspection_are_checked(self):
        for defect in ('mode', 'publication', 'inspection', 'diagnostic'):
            data = deepcopy(self.original)
            if defect == 'mode':data['cases'][0]['mode'] = 0o600
            elif defect == 'publication':data['cases'][1]['partial_products'] = True
            else:
                label = 'ordinary-word-root-repair' if defect == 'inspection' else 'loan-root-check'
                command = next(c for c in data['commands'] if c['label'] == label)
                key = 'stdout' if defect == 'inspection' else 'stderr'
                reply = json.loads(command[key])
                if defect == 'inspection':reply['core_admission'] = 'passed'
                else:reply['diagnostic']['code'] = 'S_LIBRARY'
                command[key] = json.dumps(reply)
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
