"""Transport/status controls; real provider/native receivers remain separate."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_interface import CoreSourceRejected
from surface.tools import edit, edit_command, resource_edit

SOURCE = 'module command; domain Count = 0..9; choose(n:Count) -> Count { return n; }\n'


class BodyEditCommand(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name); self.source = self.root/'client.vive'
        self.source.write_text(SOURCE)
        self.body = self.root/'body.txt'; self.body.write_text('{ return 3; }')

    def run_command(self, *args, main=edit_command.main):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = main(list(map(str, args)))
        return code, out.getvalue(), err.getvalue()

    def inspect(self, **kwargs):
        return self.run_command('inspect', self.source, '--entry', 'choose', **kwargs)

    def test_scalar_round_trip_reuses_original_revision_and_writer(self):
        before = edit.inspect(self.source, 'choose')
        code, out, err = self.inspect()
        self.assertEqual((code, err), (0, '')); self.assertEqual(json.loads(out), before)
        code, out, err = self.run_command('apply', self.source, '--entry', 'choose',
            '--expect', before['revision'], '--body-file', self.body)
        self.assertEqual((code, err), (0, '')); reply = json.loads(out)
        self.assertEqual(reply['revision'], edit.inspect(self.source, 'choose')['revision'])
        self.assertEqual(self.source.read_text(), SOURCE.replace('{ return n; }', '{ return 3; }'))

    def test_build_options_cannot_route_edit_to_native_compilation(self):
        self.source.write_text('module command; domain Count = 0..9; pub main() -> Count { return 3; }\n')
        output = self.root/'program'
        mapping = self.root/'mapping.json'
        result = subprocess.run([sys.executable, edit_command.ROOT/'surface/vive', '--entry', 'main',
                                 'edit', self.source, '--output', output, '--map', mapping],
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertFalse(output.exists())
        self.assertFalse(mapping.exists())

    def test_frontend_dispatch_keeps_json_success_and_rejection_channels(self):
        command = [sys.executable, str(edit_command.ROOT/'surface/vive'), 'edit']
        result = subprocess.run([*command, 'inspect', str(self.source), '--entry', 'choose'],
                                capture_output=True, text=True, timeout=30)
        self.assertEqual((result.returncode, result.stderr), (0, ''))
        self.assertEqual(json.loads(result.stdout), edit.inspect(self.source, 'choose'))
        self.body.write_text('{ return missing; }')
        result = subprocess.run([*command, 'apply', str(self.source), '--entry', 'choose',
            '--expect', json.loads(result.stdout)['revision'], '--body-file', str(self.body)],
            capture_output=True, text=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout), (2, ''))
        self.assertEqual(json.loads(result.stderr)['status'], 'rejected')
        self.assertEqual(self.source.read_text(), SOURCE)

    def test_provider_query_selection_is_explicit_and_preserves_reply(self):
        provider = self.root/'provider.vive'
        expected = dict(profile='scalar-0', revision='a'*40, core_admission='not-run')
        with patch.object(resource_edit, 'inspect', return_value=expected) as inspect:
            code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                '--core-library', provider, '--lake', 'pinned-lake', '--core-query', 'compiled')
            self.assertEqual((code, err), (0, '')); self.assertEqual(json.loads(out), expected)
            inspect.assert_called_once_with(self.source, 'choose', provider=provider,
                                            lake='pinned-lake', core_query='compiled')

    def test_invalid_option_combinations_never_query_or_publish(self):
        cases = [('inspect', '--expect', 'old'), ('inspect', '--body-file', self.body),
                 ('inspect', '--lake', 'pinned'), ('inspect', '--core-query', 'compiled'),
                 ('apply',), ('apply', '--expect', 'old'), ('apply', '--body-file', self.body)]
        with patch.object(edit, 'inspect') as scalar, patch.object(resource_edit, 'inspect') as provider:
            for command, *options in cases:
                code, out, err = self.run_command(command, self.source, '--entry', 'choose', *options)
                self.assertEqual((code, out), (2, '')); self.assertEqual(json.loads(err)['code'], 'E_ARGUMENT')
            scalar.assert_not_called(); provider.assert_not_called()
        self.assertEqual(self.source.read_text(), SOURCE)

    def test_source_refusal_and_tool_failures_keep_distinct_statuses(self):
        failures = [(CoreSourceRejected('provider.vive', 'refused body'), 2, 'rejected'),
                    (RuntimeError('refresh failed'), 3, 'tool-error'),
                    (ValueError('unsupported envelope'), 3, 'tool-error'),
                    (OSError('missing source'), 3, 'tool-error')]
        for error, status, label in failures:
            with self.subTest(error=error), patch.object(resource_edit, 'inspect', side_effect=error):
                code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                                                '--core-library', 'provider.vive')
                self.assertEqual((code, out), (status, '')); result = json.loads(err)
                self.assertEqual(result['status'], label)
                if isinstance(error, CoreSourceRejected):
                    self.assertEqual(result['diagnostic']['code'], 'S_CORE_REJECTED')
                    self.assertNotIn('line', result['diagnostic'])
        self.assertEqual(self.source.read_text(), SOURCE)

    def test_body_transport_bounds_precede_decoding_and_application(self):
        revision = edit.inspect(self.source, 'choose')['revision']
        for data, status, label in ((b'a'*65536+b'\xc3', 2, 'rejected'), (b'\xff', 3, 'tool-error')):
            self.body.write_bytes(data)
            with self.subTest(size=len(data)), patch.object(edit, 'apply') as apply:
                code, out, err = self.run_command('apply', self.source, '--entry', 'choose',
                                                '--expect', revision, '--body-file', self.body)
                self.assertEqual((code, out), (status, '')); self.assertEqual(json.loads(err)['status'], label)
                apply.assert_not_called()
        self.assertEqual(self.source.read_text(), SOURCE)

    def test_inspection_can_report_semantic_failure_and_legacy_exit_stays(self):
        self.source.write_text(SOURCE.replace('return n;', 'return missing;'))
        code, out, err = self.inspect()
        self.assertEqual((code, err), (0, '')); self.assertEqual(json.loads(out)['validation'], 'surface-check-failed')
        with patch.object(edit, 'inspect', side_effect=OSError('injected I/O failure')):
            self.assertEqual(self.inspect()[0], 3)
            self.assertEqual(self.inspect(main=edit.main)[0], 2)


if __name__ == '__main__': unittest.main()
