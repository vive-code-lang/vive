"""Reject incomplete Fault receipts and invented cross-ABI diagnostic parity."""
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.multi-output.admission.fault_evidence')
REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission/faults.json'


def read():
    return json.loads(REPORT.read_text())


class WordFaultEvidence(unittest.TestCase):
    def test_complete_frozen_matrix_preserves_diagnostics_and_native_projection(self):
        evidence.validate(read())

    def test_missing_commands_subjects_providers_or_observations_are_rejected(self):
        for section in ('commands', 'subjects', 'providers', 'runs'):
            data = read()
            data[section].pop()
            with self.subTest(section=section), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_erased_fault_missing_anchor_or_fabricated_native_diagnostic_is_rejected(self):
        for defect in ('erased-fault', 'missing-anchor', 'native-diagnostic', 'changed-intent'):
            data = read()
            if defect == 'changed-intent':
                data['subjects'][0]['cases'][2]['fault'] = None
            elif defect == 'native-diagnostic':
                row = next(r for r in data['runs'] if r['receiver'] == 'native')
                row['observed'][0]['fault'] = None
                command = next(c for c in data['commands'] if c['label'] == row['subject'] + '-' + row['mode'])
                command['stdout'] = '\n'.join(json.dumps(v) for v in row['observed']) + '\n'
            else:
                row = next(r for r in data['runs'] if r['receiver'] == 'reference')
                command = next(c for c in data['commands'] if c['label'] == 'reference-0')
                replies = [json.loads(line) for line in command['stdout'].splitlines()]
                if defect == 'erased-fault':
                    row['observed'][2]['fault'] = None
                    replies[0]['observed'] = row['observed']
                else:
                    row['fault_sites'].pop()
                    replies[0]['fault_sites'] = row['fault_sites']
                command['stdout'] = '\n'.join(json.dumps(v) for v in replies) + '\n'
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_weaker_builds_false_authority_or_changed_api_map_abi_is_rejected(self):
        for defect in ('sanitizer', 'publication', 'admission', 'api', 'map', 'abi', 'observer'):
            data = read()
            if defect == 'sanitizer':
                next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            elif defect == 'publication':
                data['providers'][0]['normal'][1]['absent_outputs'] = []
            elif defect == 'admission':
                data['normal_admission'] = True
            elif defect == 'abi':
                data['subjects'][0]['program'] = data['subjects'][0]['program'].replace('v0?:word', 'v0:word')
            elif defect == 'observer':
                data['subjects'][0]['observer'] = data['subjects'][0]['observer'].replace('return 4;', 'return 0;')
            else:
                row = data['subjects'][0]
                if defect == 'api':
                    row['reply']['api']['sums']['Answer'][0][1] = []
                else:
                    row['reply']['mappings'][0]['core_line'] = 10000
                command = next(c for c in data['commands'] if c['label'] == row['subject'] + '-emit')
                command['stdout'] = json.dumps(row['reply'])
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
