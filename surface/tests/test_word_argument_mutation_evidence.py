"""Reject incomplete or altered receipts for the admitted word counterexamples."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.multi-output.admission.argument_mutation_evidence')
REPORT = Path(__file__).resolve().parents[2] / 'docs/research/results/structured-word-calls/admission/argument-mutations.json'


def read():
    return json.loads(REPORT.read_text())


class WordArgumentMutationEvidence(unittest.TestCase):
    def test_all_frozen_counterexamples_are_admitted_and_detected_in_every_mode(self):
        evidence.validate(read())

    def test_missing_admission_or_observation_is_rejected(self):
        for section in ('programs', 'commands', 'runs'):
            data = read()
            data[section].pop()
            with self.subTest(section=section), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_changing_intended_or_mutated_answers_cannot_report_a_detection(self):
        for defect in ('intended', 'observed', 'detected'):
            data = read()
            row = data['runs'][0]
            if defect == 'intended':
                row['intended'] = deepcopy(row['observed'])
            elif defect == 'observed':
                row['observed'] = deepcopy(row['intended'])
                command = next(c for c in data['commands'] if c['label'] == row['subject'] + '-reference')
                command['stdout'] = json.dumps(row['observed']) + '\n'
            else:
                row['detected'] = False
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_weakened_builds_changed_programs_and_false_authority_are_rejected(self):
        for defect in ('sanitizer', 'program', 'map-authority', 'admission', 'arity', 'provider-scope'):
            data = read()
            if defect == 'sanitizer':
                command = next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))
                command['argv'].remove('-fno-sanitize-recover=all')
            elif defect == 'program':
                data['programs'][0]['mutated_core'] = data['programs'][0]['ordinary_core']
            elif defect == 'map-authority':
                data['programs'][0]['mappings'] = data['programs'][0]['ordinary_mappings']
            elif defect == 'provider-scope':
                row = next(p for p in data['programs'] if p['scope'] == 'provider')
                row['scope'] = 'wrapper'
            elif defect == 'arity':
                command = next(c for c in data['commands'] if c['label'] == 'zeroed-alias-snapshot-ordinary-inline-emit')
                receipt = json.loads(command['stdout'])
                receipt['inputs'] = 64
                command['stdout'] = json.dumps(receipt)
            else:
                data['normal_admission'] = True
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
