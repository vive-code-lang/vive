"""Literal integrity controls; this is not an executable cleanup implementation."""
import json
import importlib.util
from pathlib import Path
import unittest

HERE = Path(__file__).parents[1] / 'resources'


class ExitPolicyFreeze(unittest.TestCase):
    def test_literal_traps_and_ordinary_zero_errors_stay_distinct(self):
        cases = json.loads((HERE/'exit-policy.json').read_text())['cases']
        indexed = {c['id']: c for c in cases}
        self.assertEqual(len(indexed), 13)
        trap = indexed['read-trap-close-zero-error']['expected']
        ordinary = indexed['read-error-bypasses-guard']['expected']
        self.assertEqual(trap['status'], 'trap')
        self.assertTrue(trap['output_unchanged'])
        self.assertEqual(ordinary['status'], 'returned')
        self.assertEqual((ordinary['variant'],ordinary['primary'],ordinary['secondary']), ('Both',0,0))

    def test_observable_lifecycle_counts_are_consistent(self):
        cases = json.loads((HERE/'exit-policy.json').read_text())['cases']
        for case in cases:
            with self.subTest(case=case['id']):
                e = case['expected']; events = e['events']
                self.assertEqual(e['finalizations'],sum(event.startswith('close:') for event in events))
                self.assertEqual(e['live'],events.count('open:ok')-e['finalizations'])
                if case['flow'].startswith('early-'):
                    self.assertFalse(any(event.startswith('read:') for event in events))

    def test_finalizer_refusal_retains_an_actual_obligation(self):
        facts = json.loads((HERE/'interface-facts.json').read_text())['procedures']
        self.assertEqual(facts['cursor_destroy']['slots'][0][2:], [True,False,False])
        self.assertEqual(facts['cursor_try_destroy']['slots'][0][2:], [True,False,True])
        self.assertEqual(facts['cursor_open']['slots'][-1][2:], [False,True,False])


class ExitProviderIndependence(unittest.TestCase):
    @staticmethod
    def provider():
        spec = importlib.util.spec_from_file_location('exit_policy_model', HERE/'exit_policy_model.py')
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module.source

    def test_provider_cannot_read_expected_or_client_flow(self):
        provider = self.provider()
        for case in json.loads((HERE/'exit-policy.json').read_text())['cases']:
            # Supplying only external inputs must produce the same provider.
            external = {key: case[key] for key in ('open', 'read', 'close')}
            self.assertEqual(provider(case), provider(external))

    def test_provider_rejects_out_of_profile_payloads(self):
        provider = self.provider()
        for invalid in (-1, 64, True, '7', None):
            with self.subTest(payload=invalid), self.assertRaises(ValueError):
                provider({'open': {'ok': None}, 'read': {'ok': invalid}, 'close': {'ok': None}})
