"""Current Source receipts cannot stand in for candidate/runtime evidence."""
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.borrowed-bytes.syntax.current_evidence')
REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/syntax/position-current.json.gz'


def read():
    with gzip.open(REPORT, 'rt') as source:
        return json.load(source)


class LiteralPositionCurrent(unittest.TestCase):
    def test_all_frozen_current_checks_and_real_admissions_are_retained(self):
        evidence.validate(read())

    def test_candidate_qualification_is_separate_from_the_historical_baseline(self):
        for name in ('position-candidate-admission.json.gz', 'position-asm-admission.json.gz'):
            with self.subTest(report=name):
                with gzip.open(REPORT.with_name(name), 'rt') as source:
                    data = json.load(source)
                evidence.validate(data, phase='candidate')
                with self.assertRaises(AssertionError):
                    evidence.validate(data)

    def test_missing_cases_commands_and_admissions_refuse(self):
        for defect in ('case', 'command', 'admission'):
            data = read()
            if defect == 'case':
                data['cases'].pop()
            elif defect == 'command':
                data['commands'].pop()
            else:
                next(r for r in data['commands'] if r['label'].endswith('-Core-check'))['exit_code'] = 1
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError, IndexError)):
                evidence.validate(data)

    def test_changed_source_diagnostics_and_empty_maps_refuse(self):
        for defect in ('source', 'diagnostic', 'map'):
            data = read()
            if defect == 'source':
                data['cases'][0]['source'] = data['cases'][0]['source'].replace('0..1', '0..0')
            elif defect == 'diagnostic':
                row = next(r for r in data['commands'] if 'negative-position-check' in r['label'])
                reply = json.loads(row['stderr'])
                reply['diagnostic']['code'] = 'S_SYNTAX'
                row['stderr'] = json.dumps(reply)
            else:
                next(c for c in data['cases'] if c['products'])['products'][0]['mapping']['mappings'] = []
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_false_runtime_or_source_check_authority_refuses(self):
        for defect in ('runtime', 'source-check'):
            data = read()
            if defect == 'runtime':
                data['runtime_execution'] = True
            else:
                row = next(r for r in data['commands'] if r['label'].endswith('-check')
                           and r['argv'][0].endswith('/surface/vive') and r['exit_code'] == 0)
                reply = json.loads(row['stdout'])
                reply['core_admission'] = 'passed'
                row['stdout'] = json.dumps(reply)
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
