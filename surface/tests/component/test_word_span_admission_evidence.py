"""A passing headline cannot replace the executed Source admission obligations."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

runtime = import_module('surface.tests.libraries.word-spans.run_runtime')
ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT/'docs/research/results/readonly-word-spans'


class WordSpanAdmissionEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.candidate = json.loads(gzip.decompress((RESULTS/'source-candidate-initial.json.gz').read_bytes()))
        cls.baseline = json.loads(gzip.decompress((RESULTS/'source-baseline.json.gz').read_bytes()))
        cls.contract = runtime.load('source-cases.json')

    def validate(self, candidate):
        runtime.validate_candidate(candidate, self.baseline, self.contract, self.baseline['source_freeze'])

    def test_complete_retained_admission_passes(self):
        self.validate(self.candidate)

    def test_missing_or_duplicate_command_cannot_pass(self):
        for duplicate in (False, True):
            value = deepcopy(self.candidate)
            command = value['commands'].pop()
            if duplicate:
                value['commands'] += [command, command]
            with self.subTest(duplicate=duplicate), self.assertRaises(RuntimeError):
                self.validate(value)

    def test_failed_or_unfinished_core_admission_cannot_pass(self):
        for update in ({'returncode':1}, {'outcome':'timeout'}):
            value = deepcopy(self.candidate)
            row = next(r for r in value['commands'] if r['label'].endswith('-Core'))
            row.update(update)
            with self.subTest(update=update), self.assertRaises(RuntimeError):
                self.validate(value)

    def test_duplicate_case_and_counter_lie_are_rejected(self):
        for field in ('cases', 'core_admissions'):
            value = deepcopy(self.candidate)
            if field == 'cases':
                value['cases'].append(deepcopy(value['cases'][0]))
            else:
                value[field] -= 1
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                self.validate(value)

    def test_changed_raw_refusal_is_not_recalibrated(self):
        value = deepcopy(self.candidate)
        value['raw_controls'][0]['code'] = 'S_INVENTED'
        with self.assertRaises(RuntimeError):
            self.validate(value)

    def test_legacy_fingerprint_changes_fail_even_with_matching_raw_api(self):
        value = deepcopy(self.candidate)
        preserve = next(c['id'] for c in self.contract['cases'] if c.get('preserve_api_from_baseline'))
        row = next(r for r in value['cases'] if r['id'] == preserve)
        row['api']['fingerprint'] = 'invented'
        command = next(c for c in value['commands'] if c['label'] == preserve+'-api')
        command['stdout'] = json.dumps(row['api'])
        with self.assertRaises(RuntimeError):
            self.validate(value)


if __name__ == '__main__':
    unittest.main()
