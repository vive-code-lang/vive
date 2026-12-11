"""Transport/status controls; real provider/native receivers remain separate."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools.core_interface import CoreSourceRejected
from surface.tools import edit, edit_command, provider_snapshot, resource_edit
from surface.tests.component.test_resource_edits import interface

SOURCE = 'module command; domain Count = 0..9; choose(n:Count) -> Count { return n; }\n'


class BodyEditCommand(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(); self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve(); self.source = self.root/'client.vive'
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

    @patch.dict('os.environ', LAKE='')
    def test_native_provider_editor_binds_unused_imports(self):
        fixtures = edit_command.ROOT / 'surface/tests/editing/provider-snapshot/fixtures'
        shutil.copytree(fixtures, self.root, dirs_exist_ok=True)
        options = [self.source, '--entry', 'choose', '--core-library', self.root/'provider.vive']
        code, out, err = self.run_command('inspect', *options, '--context')
        self.assertEqual((code, err), (0, ''))
        inspected = json.loads(out)
        self.assertEqual(inspected['context_status'], 'checked-signatures')
        self.body.write_text('{ return Seed(3); }')
        with (self.root/'unused.vive').open('a') as imported:
            imported.write('\n# provider changed\n')
        code, out, err = self.run_command('apply', *options, '--expect', inspected['revision'],
                                          '--body-file', self.body)
        self.assertEqual((code, out, json.loads(err)['code']), (2, '', 'E_STALE'))
        self.assertEqual(self.source.read_bytes(), (fixtures/'client.vive').read_bytes())

    def test_provider_query_selection_is_explicit_and_preserves_reply(self):
        provider = self.root/'provider.vive'
        expected = dict(profile='scalar-0', revision='a'*40, core_admission='not-run')
        with patch.object(resource_edit, 'inspect', return_value=expected) as inspect:
            code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                '--core-library', provider, '--lake', 'pinned-lake', '--core-query', 'compiled')
            self.assertEqual((code, err), (0, '')); self.assertEqual(json.loads(out), expected)
            inspect.assert_called_once_with(self.source, 'choose', provider=provider,
                                            lake='pinned-lake', core_query='compiled')

    def test_context_joins_checked_signatures_to_the_same_provider_revision(self):
        provider = self.root/'provider.vive'
        provider.write_text('independent provider snapshot fixture\n')
        def capture(path, **_):
            return provider_snapshot.decode(path, dict(version=1, entry=str(provider),
                sources=[[str(provider), provider.read_text()]], interface=deepcopy(interface())))
        with patch.object(provider_snapshot, 'capture', side_effect=capture) as queries:
            code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                '--core-library', provider)
            self.assertEqual((code, err), (0, '')); ordinary = json.loads(out)
            before = queries.call_count
            code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                '--core-library', provider, '--context')
            self.assertEqual((code, err), (0, '')); selected = json.loads(out)
            self.assertEqual(queries.call_count-before, 2)
            self.assertEqual({k:v for k,v in selected.items()
                              if k not in ('context', 'context_status')}, ordinary)
            self.assertEqual(selected['context_status'], 'checked-signatures')
            facts = selected['context']
            self.assertEqual(facts['domains'], {'Count': [0, 9]})
            self.assertEqual(facts['functions']['choose']['parameters'], [['n', 'Count']])
            self.assertEqual(facts['functions']['choose']['body'], '{ return n; }')
            self.assertEqual(facts['boundaries']['custody'], 'no flow-sensitive obligation map')
            self.assertNotIn('custody_basis', selected)
            self.source.write_text(SOURCE.replace('return n;', 'return absent;'))
            code, out, err = self.run_command('inspect', self.source, '--entry', 'choose',
                '--core-library', provider, '--context')
            self.assertEqual((code, err), (0, '')); refused = json.loads(out)
            self.assertEqual(refused['validation'], 'surface-check-failed')
            self.assertEqual(refused['context_status'], 'unavailable-surface-check-failed')
            self.assertNotIn('context', refused)

    def test_context_rejects_unsupported_routes_before_queries_or_writes(self):
        cases = [('inspect', '--context'),
                 ('apply', '--context', '--core-library', self.root/'provider.vive',
                  '--expect', 'old', '--body-file', self.body)]
        with patch.object(edit, 'inspect') as scalar, patch.object(resource_edit, 'inspect') as provider, \
             patch.object(resource_edit, 'apply') as apply:
            for command, *options in cases:
                code, out, err = self.run_command(command, self.source, '--entry', 'choose', *options)
                self.assertEqual((code, out), (2, ''))
                self.assertEqual(json.loads(err)['code'], 'E_ARGUMENT')
            scalar.assert_not_called(); provider.assert_not_called(); apply.assert_not_called()
        self.assertEqual(self.source.read_text(), SOURCE)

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

    def test_complete_utf8_body_is_required_before_replacement(self):
        revision = edit.inspect(self.source, 'choose')['revision']
        # The multibyte character straddles the former 64 KiB read boundary.
        body = '{ /*' + 'a' * 65531 + '🍋*/ return 3; }'
        args = ('apply', self.source, '--entry', 'choose', '--expect', revision, '--body-file', self.body)
        self.body.write_bytes(body.encode('utf-8')[:65536])
        code, out, err = self.run_command(*args)
        self.assertEqual((code, out, json.loads(err)['status']), (3, '', 'tool-error'))
        self.assertEqual(self.source.read_text(), SOURCE)
        self.body.write_text(body, encoding='utf-8')
        code, out, err = self.run_command(*args)
        self.assertEqual((code, err), (0, ''))
        self.assertEqual(self.source.read_text(encoding='utf-8'), SOURCE.replace('{ return n; }', body))
        self.assertEqual(json.loads(out)['revision'], edit.inspect(self.source, 'choose')['revision'])

    def test_inspection_can_report_semantic_failure_and_legacy_exit_stays(self):
        self.source.write_text(SOURCE.replace('return n;', 'return missing;'))
        code, out, err = self.inspect()
        self.assertEqual((code, err), (0, '')); self.assertEqual(json.loads(out)['validation'], 'surface-check-failed')
        with patch.object(edit, 'inspect', side_effect=OSError('injected I/O failure')):
            self.assertEqual(self.inspect()[0], 3)
            self.assertEqual(self.inspect(main=edit.main)[0], 2)


if __name__ == '__main__': unittest.main()
