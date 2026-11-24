"""Check the Claude receipt boundary using literal meter values."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from surface.authoring.acceptance import accounting, claude_usage
from surface.tests.component.test_acceptance_accounting import fixture


MODEL = 'claude-opus-5-5'
EXPECTED = dict(input=11, cache_create=13, cache_read=17, output=19)
ROOT = Path(__file__).resolve().parents[3]


def receipt():
    return dict(type='result', is_error=False, result='literal payload',
                usage=dict(input_tokens=11, cache_creation_input_tokens=13,
                           cache_read_input_tokens=17, output_tokens=19,
                           reasoning_output_tokens=5),
                modelUsage={MODEL: dict(canonicalModel=MODEL, inputTokens=11,
                                        cacheCreationInputTokens=13, cacheReadInputTokens=17,
                                        outputTokens=19)})


def encode(value):
    return json.dumps(value).encode()


class AcceptanceClaudeUsage(unittest.TestCase):
    def test_equal_counters_supply_exact_accountant_usage(self):
        raw = encode(receipt())
        report = claude_usage.normalize(raw, 0)
        self.assertEqual(report['usage'], EXPECTED)
        self.assertEqual(report['known_token_subtotal'], 60)
        self.assertEqual(report['receipt_sha256'], sha256(raw).hexdigest())
        self.assertTrue(report['metering_complete'])
        self.assertEqual(report['audit_reasons'], [])
        self.assertNotIn('result', report)

    def test_metered_process_failure_preserves_reported_consumption(self):
        value = receipt()
        value['is_error'] = True
        report = claude_usage.normalize(encode(value), 1)
        self.assertEqual(report['process_exit'], 1)
        self.assertTrue(report['result_is_error'])
        self.assertTrue(report['metering_complete'])
        self.assertEqual(report['usage'], EXPECTED)

    def test_partial_or_mismatched_categories_leave_their_cost_unknown(self):
        value = receipt()
        value['usage'].pop('cache_read_input_tokens')
        value['modelUsage'][MODEL].update(inputTokens=12, cacheCreationInputTokens=12)
        report = claude_usage.normalize(encode(value), 0)
        self.assertEqual(report['usage'], dict(input=None, cache_create=None, cache_read=None, output=19))
        self.assertEqual(report['known_token_subtotal'], 19)
        self.assertFalse(report['metering_complete'])
        self.assertEqual(report['audit_reasons'], ['aggregate-usage', 'usage-mismatch'])

    def test_same_total_with_swapped_categories_stays_partial(self):
        value = receipt()
        value['modelUsage'][MODEL].update(inputTokens=13, cacheCreationInputTokens=11, outputTokens=19.0)
        report = claude_usage.normalize(encode(value), 0)
        self.assertEqual(report['usage'], dict(input=None, cache_create=None, cache_read=17, output=None))
        self.assertFalse(report['metering_complete'])
        self.assertIn('per-model-usage', report['audit_reasons'])

    def test_unverified_model_identity_yields_no_attributed_counts(self):
        alias = receipt()
        alias['modelUsage'][MODEL]['canonicalModel'] = MODEL+'-latest'
        mixed = receipt()
        mixed['modelUsage']['other'] = dict(canonicalModel='other', inputTokens=0,
                                            cacheCreationInputTokens=0, cacheReadInputTokens=0, outputTokens=0)
        unavailable = receipt()
        unavailable['modelUsage'] = {}
        for candidate in (alias, mixed, unavailable):
            with self.subTest(candidate=candidate):
                report = claude_usage.normalize(encode(candidate), 0)
                self.assertEqual(report['usage'], dict.fromkeys(EXPECTED))
                self.assertIn('model-identity', report['audit_reasons'])

    def test_unknowns_flow_through_failure_inclusive_accounting(self):
        registration, rows = fixture()
        value = receipt()
        value['usage'].pop('cache_read_input_tokens')
        attempt_usage = claude_usage.normalize(encode(value), 1)['usage']
        rows[0]['attempts'].insert(0, dict(status='provider-error', accepted=False, usage=attempt_usage))
        model = accounting.evaluate(registration, rows)['models'][0]
        surface = model['treatments']['surface']
        self.assertEqual(surface['known_provider_tokens'], 283)
        self.assertIsNone(surface['provider_tokens_per_accepted'])
        self.assertFalse(model['conditional_sample_gate'])

    def test_malformed_or_missing_stdout_stays_unknown(self):
        for raw, reason in [(b'', 'missing-result'), (b'{"usage":', 'invalid-json'),
                            (b'{"is_error":false,"is_error":true}', 'invalid-json'),
                            (b'{"output_tokens":NaN}', 'invalid-json'),
                            (b'{"type":"message"}', 'invalid-result')]:
            with self.subTest(raw=raw):
                report = claude_usage.normalize(raw, -2)
                self.assertEqual(report['usage'], dict.fromkeys(EXPECTED))
                self.assertEqual(report['audit_reasons'], [reason])
                self.assertEqual(report['process_exit'], -2)

    def test_cli_creates_report_and_refuses_to_overwrite(self):
        with TemporaryDirectory() as scratch:
            raw = Path(scratch) / 'stdout.json'
            report = Path(scratch) / 'report.json'
            raw.write_bytes(b'')
            command = [sys.executable, '-B', '-m', 'surface.authoring.acceptance.claude_usage',
                       str(raw), '--process-exit', '130', '--output', str(report)]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            saved = report.read_bytes()
            self.assertEqual(json.loads(saved)['usage'], dict.fromkeys(EXPECTED))
            raw.write_bytes(encode(receipt()))
            result = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(report.read_bytes(), saved)
            report.unlink()
            result = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(report.read_bytes())['usage'], EXPECTED)
