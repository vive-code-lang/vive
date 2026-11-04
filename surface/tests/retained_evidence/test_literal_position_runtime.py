"""Frozen values, exact Faults and independent native traces stay mandatory."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.borrowed-bytes.syntax.runtime_evidence')
REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/syntax/position-baseline-runtime.json.gz'


def read(path=REPORT):
    with gzip.open(path, 'rt') as source:
        return json.load(source)


class LiteralPositionRuntime(unittest.TestCase):
    def test_complete_source_manual_and_observer_evidence(self):
        for path in (REPORT, REPORT.with_name('position-merged-runtime.json.gz'),
                     REPORT.with_name('position-candidate-runtime.json.gz'),
                     REPORT.with_name('position-asm-runtime.json.gz')):
            with self.subTest(report=path.name):
                evidence.validate(read(path))

    def test_missing_observations_cases_or_admission_refuse(self):
        for defect in ('observation', 'tape', 'admission'):
            data = read()
            if defect == 'observation': data['report']['observations'].pop()
            elif defect == 'tape': data['reference_cases'][0]['cases'].pop()
            else: next(r for r in data['report']['commands'] if r['label'].endswith('-Core-check'))['exit_code'] = 1
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_changed_answer_trace_or_weakened_sanitizers_refuse(self):
        for defect in ('answer', 'trace', 'flags'):
            data = read(); report = data['report']
            if defect == 'answer': data['reference_cases'][0]['cases'][0]['words'] = [999]
            elif defect == 'trace':
                row = next(r for r in report['observations'] if r['receiver'] == 'native' and r['observed']['trace'])
                row['observed']['trace'].reverse()
            else:
                next(r for r in report['commands'] if r['label'].endswith('-sanitized-build'))['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                evidence.validate(data)

    def test_erased_fault_wrong_anchor_or_false_candidate_phase_refuse(self):
        for defect in ('fault', 'anchor', 'phase'):
            data = read(); report = data['report']
            row = next(r for r in report['observations'] if r['receiver'] == 'reference' and r['observed']['fault_sites'])
            if defect == 'fault': next(r for r in row['observed']['observations'] if r['fault'])['fault'] = None
            elif defect == 'anchor': row['observed']['fault_sites'][0]['location'] += '0'
            else: report['phase'] = 'candidate'
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
