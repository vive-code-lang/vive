"""Check GLM gateway receipt inspection without credentials or requests."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from surface.authoring.acceptance import glm_receipt


ROOT = Path(__file__).resolve().parents[3]


def completion():
    return dict(object='chat.completion', model='vllm/GLM-5.3-NVFP4',
                choices=[dict(finish_reason='stop', message=dict(content='private generated text'))],
                usage=dict(prompt_tokens=100, completion_tokens=20, total_tokens=120,
                           prompt_tokens_details=dict(cached_tokens=70, created_cache_tokens=40),
                           completion_tokens_details=dict(reasoning_tokens=5)))


def inspect(value, process_exit=0):
    return glm_receipt.inspect_receipt(json.dumps(value).encode(), process_exit)


class AcceptanceGlmReceipt(unittest.TestCase):
    def test_keeps_totals_and_each_detail_without_assuming_disjoint_cache_buckets(self):
        raw = json.dumps(completion()).encode()
        report = glm_receipt.inspect_receipt(raw, 0)
        self.assertTrue(report['counter_checks_passed'])
        self.assertTrue(report['gateway_model_matches'])
        self.assertEqual(report['reported_totals'], dict(prompt_tokens=100, completion_tokens=20, total_tokens=120))
        self.assertEqual(report['reported_details'], dict(
            prompt_tokens_details=dict(cached_tokens=70, created_cache_tokens=40),
            completion_tokens_details=dict(reasoning_tokens=5)))
        self.assertEqual(report['receipt_sha256'], sha256(raw).hexdigest())
        self.assertNotIn('usage', report)
        self.assertNotIn('private generated text', json.dumps(report))

    def test_fingerprint_is_comparable_without_copying_provider_text(self):
        first = 'vllm-dev+example-tp8-a'
        response = completion() | {'system_fingerprint': first}
        report = inspect(response)
        digest = report['reported_fingerprint_sha256']
        self.assertEqual(digest, sha256(first.encode()).hexdigest())
        self.assertNotIn(first, json.dumps(report))
        response['system_fingerprint'] = 'vllm-dev+example-tp8-b'
        self.assertNotEqual(inspect(response)['reported_fingerprint_sha256'], digest)

    def test_missing_or_malformed_fingerprint_does_not_invalidate_meter(self):
        for value in (None, {}, '', ' ', 'build\nprivate', '\ud800'):
            with self.subTest(value=value):
                report = inspect(completion() | {'system_fingerprint': value})
                self.assertIsNone(report['reported_fingerprint_sha256'])
                self.assertTrue(report['counter_checks_passed'])

    def test_interruption_keeps_all_counts_unknown(self):
        report = glm_receipt.inspect_receipt(b'', 130)
        self.assertEqual(report['process_exit'], 130)
        self.assertEqual(report['audit_reasons'], ['missing-response'])
        self.assertEqual(list(report['reported_totals'].values()), [None, None, None])
        self.assertFalse(report['counter_checks_passed'])
        self.assertIsNone(report['reported_fingerprint_sha256'])

    def test_completed_saved_meter_survives_process_failure(self):
        response = completion()
        response['choices'][0]['finish_reason'] = 'length'
        report = inspect(response, 1)
        self.assertEqual(report['process_exit'], 1)
        self.assertEqual(report['finish_reason'], 'length')
        self.assertEqual(report['reported_totals']['total_tokens'], 120)

    def test_missing_identity_or_finish_keeps_counters_unattributed(self):
        for change, reason in [
            ({'model': 'other-model'}, 'model-identity'),
            ({'model': None}, 'model-identity'),
            ({'choices': [{'finish_reason': None}]}, 'unfinished-completion'),
            ({'choices': [{'finish_reason': 'stop'}] * 2}, 'unfinished-completion'),
            ({'object': 'chat.completion.chunk'}, 'invalid-completion'),
            ({'error': {'message': 'provider failed'}}, 'invalid-completion'),
        ]:
            with self.subTest(change=change):
                report = inspect(completion() | {'system_fingerprint': 'vllm-unknown'} | change)
                self.assertEqual(report['audit_reasons'], [reason])
                self.assertIsNone(report['reported_totals']['total_tokens'])
                self.assertIsNone(report['reported_fingerprint_sha256'])

    def test_inconsistent_or_invalid_totals_are_disputed(self):
        for value, reason in [(121, 'inconsistent-total'), (120.0, 'missing-or-invalid-totals'),
                              (True, 'missing-or-invalid-totals'), (None, 'missing-or-invalid-totals')]:
            with self.subTest(value=value):
                response = completion()
                response['usage']['total_tokens'] = value
                report = inspect(response)
                self.assertEqual(report['audit_reasons'], [reason])
                self.assertEqual(list(report['reported_totals'].values()), [None, None, None])

    def test_missing_or_out_of_bounds_breakdowns_keep_confirmed_totals(self):
        response = completion()
        response['usage']['prompt_tokens_details'] = {'cached_tokens': 101}
        response['usage']['completion_tokens_details'] = {'reasoning_tokens': True}
        report = inspect(response)
        self.assertFalse(report['counter_checks_passed'])
        self.assertEqual(report['reported_totals']['total_tokens'], 120)
        self.assertEqual(report['audit_reasons'], ['exceeds-parent-cached-tokens',
                         'missing-or-invalid-created-cache-tokens', 'missing-or-invalid-reasoning-tokens'])
        for bucket in report['reported_details'].values():
            self.assertTrue(all(value is None for value in bucket.values()))

    def test_malformed_and_ambiguous_receipts_are_rejected(self):
        for raw in (b'{"choices":', b'{"usage":{"total_tokens":12,"total_tokens":13}}',
                    b'{"completion_tokens":NaN}', b'\xff'):
            with self.subTest(raw=raw):
                report = glm_receipt.inspect_receipt(raw, 0)
                self.assertEqual(report['audit_reasons'], ['invalid-json'])

    def test_cli_records_unknown_and_preserves_existing_report(self):
        with TemporaryDirectory() as scratch:
            raw = Path(scratch) / 'response.json'
            report = Path(scratch) / 'report.json'
            raw.write_bytes(b'')
            command = [sys.executable, '-B', '-m', 'surface.authoring.acceptance.glm_receipt',
                       str(raw), '--process-exit', '130', '--output', str(report)]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            saved = report.read_bytes()
            self.assertEqual(json.loads(saved)['audit_reasons'], ['missing-response'])
            raw.write_text(json.dumps(completion()))
            result = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertEqual(report.read_bytes(), saved)
