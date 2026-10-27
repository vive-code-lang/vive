"""Reject missing profiles and changed observations in the inference replay."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.inference.contexts.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class InferenceContextEvidence(unittest.TestCase):
    def test_isolated_assignment_cohort_is_separate_and_complete(self):
        evidence = json.loads((ROOT / 'docs/spec/results/surface-inference-assignment.json').read_text())
        validate(evidence, isolated=True)
        with self.assertRaises(AssertionError): validate(evidence)
        for source in ('assign.vive', 'branch.vive', 'loop.vive'):
            with self.subTest(source=source):
                changed = copy.deepcopy(evidence)
                rows = changed['runs']['gcc']['observations']
                row = next(r for r in rows if r['source'] == source and r['strategy'] == 'shared')
                row['native']['sanitized'][1]['words'] = [0]
                with self.assertRaises(AssertionError): validate(changed, isolated=True)

    def test_exact_frozen_observations_and_controls(self):
        evidence = json.loads((ROOT / 'docs/spec/results/surface-inference-contexts.json').read_text())
        validate(evidence)
        for corruption in ('value', 'trap', 'entry', 'profile', 'refusal', 'mutation', 'stderr', 'source'):
            with self.subTest(corruption=corruption):
                changed = copy.deepcopy(evidence)
                run = changed['runs']['clang']
                if corruption == 'value': run['observations'][0]['native']['O2'][1]['words'] = [0]
                elif corruption == 'trap': run['observations'][0]['reference'][-1]['ok'] = True
                elif corruption == 'entry': run['observations'].pop()
                elif corruption == 'profile': run['observations'][0]['native'].pop('sanitized')
                elif corruption == 'refusal': run['bare_constructor_refusal']['code'] = 'S_MATCH'
                elif corruption == 'mutation': run['controls'][0]['admitted'] = False
                elif corruption == 'stderr': run['sanitizer_execution_stderr_audit']['nonempty'] = ['diagnostic']
                else: run['source_state_end']['tracked_clean'] = False
                with self.assertRaises(AssertionError): validate(changed)


if __name__ == '__main__': unittest.main()
