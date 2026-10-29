"""Forced ordinary exits must exercise parsed source, including wrong policies."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.nested.continuations import validate

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'


class OperationSourceLifecycleEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((RESULTS/'surface-nested-source-refusals.json').read_text())

    def test_every_forced_exit_matches_the_independent_receiver(self):
        self.assertEqual(validate(self.record,source=True),
                         dict(reference=30,native=180,mutant_reference=14,mutant_native=14))

    def test_a_missing_refusal_or_weakened_sanitizer_is_not_a_pass(self):
        for mutation in ('missing','sanitizer','unparsed','wrong-observation'):
            record=deepcopy(self.record)
            if mutation=='missing':
                record['commands']=[c for c in record['commands'] if not c['label'].startswith('both-refuse-')]
            elif mutation=='sanitizer':record['environment']['ASAN_OPTIONS']='detect_leaks=0'
            elif mutation=='unparsed':record['scope']='internal-plan and hand-Core forced ordinary exits; no public Surface nesting'
            else:
                receipt=next(c for c in record['commands'] if c['label']=='observer-refuses-experimental-source-reference')
                rows=[json.loads(s) for s in receipt['stdout'].splitlines()]
                for row in rows:row['words'][2]=0
                receipt['stdout']='\n'.join(map(json.dumps,rows))+'\n'
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate(record,source=True)


if __name__=='__main__':unittest.main()
