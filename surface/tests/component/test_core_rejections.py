"""Only the query process's explicit source status can become a rejection."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from surface.tools import cli, core_interface, native_frontend
from surface.tools import context


class CoreRejections(unittest.TestCase):
    def invoke(self, status, stdout='', stderr='', engine='interpreted', build_status=0):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'provider.vive'
            source.write_text('')
            results = [subprocess.CompletedProcess([], build_status, '', 'build detail' if build_status else ''),
                       subprocess.CompletedProcess([], status, stdout, stderr)]
            with patch.object(core_interface.subprocess, 'run', side_effect=results) as process:
                try:
                    return core_interface.query(source, lake=sys.executable, engine=engine)
                finally:
                    self.assertEqual(process.call_count, 1 if build_status else 2)

    def test_explicit_source_status_in_both_engines_preserves_cause(self):
        for engine in ('interpreted', 'compiled'):
            with self.subTest(engine=engine), self.assertRaises(core_interface.CoreSourceRejected) as caught:
                self.invoke(65, stderr='provider.vive:7: live LateAck has no disposer', engine=engine)
            record = caught.exception.record()
            self.assertEqual(record['code'], 'S_CORE_REJECTED')
            self.assertEqual(record['phase'], 'core-declarations')
            self.assertTrue(record['source'].endswith('/provider.vive'))
            self.assertEqual(record['message'], 'stderr:\nprovider.vive:7: live LateAck has no disposer')
            self.assertNotIn('line', record)
            self.assertNotIn('column', record)

    def test_partial_success_json_is_never_published_on_rejection(self):
        with self.assertRaises(core_interface.CoreSourceRejected) as caught:
            self.invoke(65, '{"procedures":[],"nominals":[]}', 'source rejected')
        self.assertIn('stdout:', caught.exception.detail)
        self.assertIn('source rejected', caught.exception.detail)

    def test_build_exit_65_is_still_a_tool_failure(self):
        for engine in ('interpreted', 'compiled'):
            with self.subTest(engine=engine), self.assertRaises(RuntimeError) as caught:
                self.invoke(0, build_status=65, engine=engine)
            self.assertNotIsInstance(caught.exception, core_interface.CoreSourceRejected)
            self.assertIn('dependency build failed', str(caught.exception))

    def test_io_usage_unknown_and_crash_exits_are_not_source_errors(self):
        for code in (1, 2, 3, 64, 66, 127, -11):
            with self.subTest(code=code), self.assertRaises(RuntimeError) as caught:
                self.invoke(code, stderr='provider.vive:7: could resemble a source message')
            self.assertNotIsInstance(caught.exception, core_interface.CoreSourceRejected)

    def test_bounded_diagnostic_keeps_both_stream_tails(self):
        with self.assertRaises(core_interface.CoreSourceRejected) as caught:
            self.invoke(65, 'a'*5000 + 'stdout end', 'b'*5000 + 'stderr end')
        self.assertLess(len(caught.exception.detail), 6100)
        self.assertIn('stdout end', caught.exception.detail)
        self.assertIn('stderr end', caught.exception.detail)

    def test_cli_and_context_publish_rejection_without_partial_artifacts(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            source = root / 'main.vive'
            source.write_text('import proc invalid_provider\npub fn main():word => 7\n')
            provider = root / 'provider.vive'
            provider.write_text('pub proc invalid_provider() ok - err -\n  invalid_provider_instruction\nend\n')
            output = root / 'output.vive'
            output.write_text('previous artifact')
            cause = f"{provider}:2: unknown or malformed instruction 'invalid_provider_instruction'"
            error = core_interface.CoreSourceRejected(provider, f'stderr:\n{cause}')
            calls = [(cli.main, ['core-api', str(provider)]),
                     (cli.main, ['check', str(source), '--core-library', str(provider)]),
                     (cli.main, ['emit-core-export', str(source), '--entry', 'main',
                                 '--core-library', str(provider), '--output', str(output)]),
                     (context.main, [str(source), '--entry', 'main', '--core-library', str(provider),
                                     '--core-query', 'compiled'])]
            # The host commands receive the subprocess rejection. The native commands
            # admit the same invalid provider directly through Core's source loader.
            with patch.object(core_interface, 'query', side_effect=error):
                for entry, args in calls:
                    stdout, stderr = io.StringIO(), io.StringIO()
                    with self.subTest(args=args), redirect_stdout(stdout), redirect_stderr(stderr):
                        self.assertEqual(entry(args), 2)
                        self.assertEqual(stdout.getvalue(), '')
                        reply = json.loads(stderr.getvalue())
                        self.assertEqual(reply['status'], 'rejected')
                        diagnostic = reply['diagnostic']
                        self.assertEqual(diagnostic['code'], 'S_CORE_REJECTED')
                        self.assertEqual(diagnostic['source'], str(provider))
                        if args[0] == 'core-api' or entry is context.main:
                            self.assertEqual(diagnostic['phase'], 'core-declarations')
                            self.assertIn(cause, diagnostic['message'])
                        else:
                            self.assertEqual(diagnostic['phase'], 'core-admission')
                            self.assertEqual(diagnostic['line'], 2)
                            self.assertIn('invalid_provider_instruction', diagnostic['message'])
                        self.assertEqual(output.read_text(), 'previous artifact')

    def test_frame_import_locates_unresolved_path_and_invalid_dependency(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            client, dependency = root/'client.vive', root/'dep.vive'
            client.write_text('import "dep.vive" (update)\nproc run(x:word) ok x err x\n  tail update x\nend\n')
            with redirect_stderr(io.StringIO()) as errors:
                self.assertEqual(cli.main(['check', str(client)]), 2)
                issue = json.loads(errors.getvalue())['diagnostic']
            self.assertEqual((issue['code'], issue['source'], issue['line']), ('S_IMPORT', str(client), 1))
            self.assertIn(str(dependency), issue['message'])

            dependency.write_text("pub proc update(x:word) ok x err x\n  set missing 0\n  return ok\nend\n")
            with redirect_stderr(io.StringIO()) as errors:
                self.assertEqual(cli.main(['check', str(client)]), 2)
                issue = json.loads(errors.getvalue())['diagnostic']
            self.assertEqual((issue['code'], issue['phase'], issue['source'], issue['line']),
                             ('S_CORE_REJECTED', 'core-admission', str(dependency), 2))
            self.assertIn("unknown slot 'missing'", issue['message'])
            self.assertNotIn('column', issue)
            with self.assertRaises(native_frontend.Diagnostic) as caught:
                native_frontend.request('check', path=client)
            problem = caught.exception
            self.assertEqual((problem.token.source, problem.token.line, problem.token.column), (str(dependency), 2, None))
            self.assertIn(f'{dependency}:2: S_CORE_REJECTED:', str(problem))

    def test_frame_origin_keeps_argument_and_declarations(self):
        with tempfile.TemporaryDirectory(prefix='frame: 7: ') as directory:
            root = Path(directory).resolve()
            provider, client = root/'vendor.vive', root/'client.vive'
            provider.write_text('pub frame Fee n:word\n  expose n\npub fn inspect(x:&word):word => word(x)\n')
            client.write_text('import vendor (Fee, inspect)\n'
                              'pub proc relay(%Fee, out?:word) ok(=,out) err(=)\n  out = inspect(&n)\n')
            with self.assertRaises(native_frontend.Diagnostic) as caught:
                native_frontend.request('check', path=client)
            problem = caught.exception
            self.assertEqual(problem.token, native_frontend.Site('n', 3, 18, str(client)))
            issue = problem.record()
            self.assertEqual((issue['code'], issue['category'], issue['rule']),
                             ('S_FRAME_ORIGIN', 'semantic', 'S-FRAME-001'))
            self.assertEqual([(r['source'], r['line']) for r in issue['related']],
                             [(str(provider), 3), (str(provider), 1)])
            self.assertIn("parameter 'x'", issue['related'][0]['message'])
            self.assertIn('Copy its value to a local', issue['message'])
            with self.assertRaises(native_frontend.Diagnostic) as caught:
                native_frontend.request('provider-snapshot', path=client)
            self.assertEqual(caught.exception.record(), dict(issue, phase='core-declarations'))

    def test_cli_keeps_genuine_tool_error_category_and_exit(self):
        for error in (RuntimeError('build failed'), OSError('missing import'),
                      subprocess.TimeoutExpired('query', 1)):
            stdout, stderr = io.StringIO(), io.StringIO()
            with self.subTest(error=error), patch.object(core_interface, 'query', side_effect=error), \
                    redirect_stdout(stdout), redirect_stderr(stderr):
                code = cli.main(['core-api', 'provider.vive'])
            self.assertEqual(code, 3)
            self.assertEqual(stdout.getvalue(), '')
            self.assertEqual(json.loads(stderr.getvalue())['status'], 'tool-error')


if __name__ == '__main__':
    unittest.main()
