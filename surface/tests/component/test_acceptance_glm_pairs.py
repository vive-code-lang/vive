"""Offline GLM preflight controls, not provider receipts."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from surface.authoring.acceptance.glm_pairs import audit
from surface.tests.component.test_acceptance_glm_receipt import completion


class PairCheck(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.cli, self.gateway = {}, {}
        for i, case in enumerate(('generation', 'repeat', 'repair', 'interruption')):
            response = completion() | {'id': f'private-{i}'}
            cached = 0 if i == 0 else 50
            response['usage']['prompt_tokens_details']['cached_tokens'] = cached
            raw = json.dumps(response).encode()
            (self.root / (case + '.json')).write_bytes(raw)
            row = dict(request_sha256=sha256(case.encode()).hexdigest(), process_exit=0,
                       model=response['model'])
            self.gateway[case] = dict(row, version='gateway-1', receipt_sha256=sha256(raw).hexdigest())
            self.cli[case] = dict(row, version='cli-1', counters=dict(input_tokens=100,
                cached_input_tokens=cached, cache_write_tokens=40, output_tokens=20, reasoning_output_tokens=5))
        self.cli['interruption']['process_exit'] = 130

    def write(self):
        for name, rows in [('cli', self.cli), ('gateway', self.gateway)]:
            (self.root / (name + '.json')).write_text(json.dumps(rows))

    def run_cli(self, expected):
        self.write()
        output = self.root / 'comparison.json'
        run = subprocess.run([sys.executable, '-B', '-m', 'surface.authoring.acceptance.glm_pairs',
                              self.root, '--output', output], capture_output=True, text=True)
        self.assertEqual(run.returncode, expected, run.stderr)
        text = output.read_text()
        self.assertNotIn('private', text)
        self.assertNotIn(self.cli['repair']['request_sha256'], text)
        return json.loads(text)

    def test_complete_counters_are_not_a_disjointness_certificate(self):
        report = self.run_cli(0)
        self.assertTrue(report['complete'])
        self.assertFalse(report['disjoint_usage_established'])
        self.assertNotIn('usage', report['cases']['repeat'])

    def test_interrupted_gateway_does_not_zero_or_discard_cli_counts(self):
        (self.root / 'interruption.json').write_bytes(b'')
        self.gateway['interruption'].update(process_exit=130, receipt_sha256=sha256(b'').hexdigest())
        row = self.run_cli(2)['cases']['interruption']
        self.assertEqual(row['cli']['output_tokens'], 20)
        self.assertIsNone(row['gateway']['output_tokens'])
        self.assertIn('output_tokens', row['unknown'])

    def test_matching_totals_cannot_hide_reclassified_cache_or_reasoning(self):
        self.cli['repair']['counters'].update(cached_input_tokens=40, cache_write_tokens=50,
                                              reasoning_output_tokens=None)
        row = self.run_cli(2)['cases']['repair']
        self.assertEqual(row['disputed'], ['cache_write_tokens', 'cached_input_tokens'])
        self.assertEqual(row['unknown'], ['reasoning_output_tokens'])

    def test_replayed_request_and_drift_fail_despite_equal_counts(self):
        self.cli['repair']['request_sha256'] = self.cli['repeat']['request_sha256']
        self.write()
        with self.assertRaisesRegex(ValueError, 'unpaired'):
            audit(self.root)
        self.gateway['repair']['request_sha256'] = self.cli['repair']['request_sha256']
        self.write()
        with self.assertRaisesRegex(ValueError, 'reused request'):
            audit(self.root)

    def test_modified_response_and_version(self):
        self.gateway['repeat']['version'] = 'gateway-2'
        self.write()
        with self.assertRaisesRegex(ValueError, 'version changed'):
            audit(self.root)
        (self.root / 'repeat.json').write_bytes(b'{}')
        with self.assertRaisesRegex(ValueError, 'digest mismatch'):
            audit(self.root)
