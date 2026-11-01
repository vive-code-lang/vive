"""Exact grants and guarded host observations must retain their receipts."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_normal_host_evidence as host

REPORTS = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission'


class NormalByteHostEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads((REPORTS / 'normal-host.json').read_text())

    def test_complete_exact_grants_and_host_observations(self):
        host.validate(deepcopy(self.original))

    def test_missing_work_or_wrong_grant_is_rejected(self):
        for defect in ('commands', 'artifacts', 'observations', 'cases', 'grant'):
            data = deepcopy(self.original)
            if defect == 'grant':
                row = next(c for c in data['commands'] if c['label'] == 'inline-run-grant-exact')
                row['argv'][-1] = '$RUNS/inline/provider.vive'
            else:data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                host.validate(data)

    def test_invalid_input_payload_or_alias_call_counts_cannot_pass(self):
        mutations = [
            ('inline-run-O0-left-bad-first', dict(ok=False, words=[], host_calls=1)),
            ('inline-ignore-O0-left-bad-payload', dict(ok=False, words=[], host_calls=0)),
            ('inline-whole-O0-alias-same-output-pointer', dict(ok=True, words=[1, 4], host_calls=1)),
            ('inline-run-O0-null-empty', dict(ok=False, words=[], host_calls=0))]
        for label, reply in mutations:
            data = deepcopy(self.original)
            next(c for c in data['commands'] if c['label'] == label)['stdout'] = json.dumps(reply)
            with self.subTest(label=label), self.assertRaises((AssertionError, KeyError)):
                host.validate(data)

    def test_sanitizer_reference_and_false_output_claims_are_checked(self):
        for defect in ('sanitizer', 'reference', 'publication'):
            data = deepcopy(self.original)
            if defect == 'sanitizer':
                row = next(c for c in data['commands'] if c['label'] == 'inline-run-sanitized-build')
                row['argv'].remove('-fno-sanitize-recover=all')
            elif defect == 'reference':
                next(c for c in data['commands'] if c['label'] == 'inline-run-reference-foreign')['exit_code'] = 0
            else:
                row = next(c for c in data['commands'] if c['label'] == 'inline-whole-O0-alias-null-first-output')
                row['stdout'] = json.dumps(dict(ok=False, words=[0, 0], host_calls=0))
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                host.validate(data)


if __name__ == '__main__':
    unittest.main()
