"""Wrong policies must be admitted and disagree with the independent receiver."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.split.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class SplitEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT/'docs/spec/results/surface-operation-split-runtime.json').read_text())

    def test_literal_outputs_and_mutant_disagreement_sets(self):
        validate(self.record)

    def test_refusal_custody_and_wrong_policy_evidence_cannot_disappear(self):
        for mutation in ('missing-denial', 'false-reference', 'mutant-rejected', 'weak-sanitizer', 'dirty-source'):
            record = deepcopy(self.record)
            if mutation == 'missing-denial':
                record['commands'] = [r for r in record['commands'] if r['label'] != 'baseline-gcc_O2-7-1-1']
            elif mutation == 'false-reference':
                record['observations']['accept-stale-ack-reference'] = deepcopy(record['observations']['baseline-reference'])
            elif mutation == 'mutant-rejected':
                next(r for r in record['commands'] if r['label']=='wrong-local-value-check')['exit_code']=1
            elif mutation == 'weak-sanitizer':
                next(r for r in record['commands'] if r['label']=='baseline-sanitized-cc')['argv'].remove('-fno-sanitize-recover=all')
            else:
                record['working_changes'] = [' M surface/tests/operations/split/driver.vive.inc']
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(record)


if __name__ == '__main__':
    unittest.main()
