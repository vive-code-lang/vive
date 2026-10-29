"""Proposed failure scopes stay outside the ordinary source loader."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load

HERE = Path(__file__).resolve().parent / 'resources/failure-scope'


class FailureScopeGate(unittest.TestCase):
    def test_malformed_finalizer_matrix_is_distinct_from_invalid_success(self):
        corpus = json.loads((HERE / 'finalizer-error-cases.json').read_text())
        self.assertEqual(len(corpus['cases']), 8)
        keys = {(c['policy'], c['input'][4], c['input'][7]) for c in corpus['cases']}
        self.assertEqual(keys, {(p,f,m) for p in ('keep','replace') for f in (1,3) for m in (1,3)})
        for case in corpus['cases']:
            self.assertEqual(case['provider_variant'], 'second-finalizer-error-5')
            self.assertEqual((case['expected']['kind'], case['expected']['payload']), ('trap', None))
            self.assertEqual(case['expected']['allocation_and_io'], [2,2,8,16,3,3,231,2,2])
            self.assertEqual(case['expected']['events'][-2], 'release:2:11:refused')

    def test_explicit_failure_returns_have_both_policy_controls(self):
        cases = json.loads((HERE / 'source-neighbors.json').read_text())['cases']
        variants = {c['id']: c for c in cases if c['id'].startswith('explicit-return-')}
        self.assertEqual(set(variants), {'explicit-return-keep', 'explicit-return-replace'})
        for case in variants.values():
            self.assertEqual(case['experimental'], 'admit')
            self.assertTrue(any('return Err(e);' in new for _,new in case['edits']))

    def test_all_frozen_candidates_remain_closed_in_normal_loader(self):
        source = (HERE / 'client.vive.in').read_text()
        corpus = json.loads((HERE / 'source-neighbors.json').read_text())
        for case in corpus['cases']:
            candidate = source
            for old, new in case['edits']:
                self.assertIn(old, candidate)
                candidate = candidate.replace(old, new)
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary) / 'candidate.vive'
                path.write_text(candidate)
                with self.assertRaises(Diagnostic) as caught:
                    load(path)
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
                self.assertEqual(caught.exception.message, 'statement is outside scalar-0')
                self.assertEqual(caught.exception.token.text, 'using')

    def test_keep_expectations_name_real_histories_and_preserve_zero_error(self):
        baseline = json.loads((HERE.parent / 'stored-choice/lossless/cases.json').read_text())
        cases = {case['id']: case for case in baseline['cases']}
        keep = json.loads((HERE / 'keep-cases.json').read_text())
        self.assertEqual(len(keep['cases']), 10)
        self.assertEqual(len({case['baseline_id'] for case in keep['cases']}), 10)
        for case in keep['cases']:
            self.assertIn(case['baseline_id'], cases)
        zero = next(c for c in keep['cases'] if c['baseline_id'] == 'zero-primary-cleanup-refuses')
        self.assertEqual((zero['kind'], zero['payload']), ('err', 0))
        self.assertEqual(cases[zero['baseline_id']]['expected']['payload'], 3)
