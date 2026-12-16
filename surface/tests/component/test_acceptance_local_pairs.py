"""Offline sampler controls; no model invocation or held-out material."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from surface.authoring.acceptance.local_pairs import audit


class LocalPairs(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.tapes = {}
        for role in ('runner', 'meter'):
            cases = {}
            for i, case in enumerate(('generation', 'repeat', 'repair', 'interruption')):
                cases[case] = dict(request_sha256=str(i) * 64, prompt_ids=[4, 7 if i < 2 else 9],
                                   sampled_ids=[123456, 43, 53] if i < 3 else [42],
                                   settled=True, exit=130 if i == 3 else 0)
            pins = {key: str(i) * 64 for i, key in enumerate(('weights', 'tokenizer', 'template', 'backend', 'settings'))}
            self.tapes[role] = dict(role=role, pins=pins, persistent_cache=False, speculative=False, cases=cases)

    def save(self):
        for name, tape in self.tapes.items():
            (self.root / (name + '.json')).write_text(json.dumps(tape))

    def run_cli(self, expected):
        self.save()
        out = self.root / 'report.json'
        run = subprocess.run([sys.executable, '-m', 'surface.authoring.acceptance.local_pairs',
                              self.root, '--output', out], text=True, capture_output=True)
        self.assertEqual(run.returncode, expected, run.stderr)
        text = out.read_text()
        self.assertNotIn('123456', text)
        return json.loads(text)

    def test_counts_committed_ids_once(self):
        data = self.run_cli(0)
        self.assertTrue(data['complete'])
        self.assertEqual(data['cases']['repeat']['usage'], dict(input=2, output=3, cache_create=0, cache_read=0))
        self.assertEqual(data['cases']['interruption']['usage']['output'], 1)
        self.assertFalse(data['independent_capture_established'])

    def test_agreeing_partial_receipts_are_not_final(self):
        for tape in self.tapes.values():
            tape['cases']['interruption']['settled'] = False
        result = self.run_cli(2)['cases']['interruption']
        self.assertIsNone(result['usage'])
        self.assertEqual(result['observed']['meter']['output'], 1)

    def test_same_counts_different_order_and_lost_suffix(self):
        cases = self.tapes['meter']['cases']
        cases['repair']['sampled_ids'].reverse()
        cases['interruption']['sampled_ids'].append(99)
        data = self.run_cli(2)['cases']
        self.assertEqual(data['repair']['disputed'], ['sampled_ids'])
        self.assertIsNone(data['interruption']['usage'])
        self.assertEqual(data['interruption']['observed']['meter']['output'], 2)

    def test_mispaired_and_invalid_tapes(self):
        meter = self.tapes['meter']
        cases = meter['cases']
        for row, key, bad in [(meter, 'role', 'runner'), (meter, 'persistent_cache', True),
                              (meter, 'speculative', True), (meter['pins'], 'template', 'e' * 64),
                              (cases['repair'], 'request_sha256', 'f' * 64),
                              (cases['repair'], 'request_sha256', '0' * 64),
                              (cases['repeat'], 'prompt_ids', [11]), (cases['repeat'], 'sampled_ids', [True]),
                              (cases['interruption'], 'exit', 0)]:
            with self.subTest(key=key, bad=bad):
                old = row[key]
                row[key] = bad
                self.save()
                with self.assertRaises(ValueError):
                    audit(self.root)
                row[key] = old
