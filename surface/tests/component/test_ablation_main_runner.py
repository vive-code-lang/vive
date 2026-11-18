"""Failure-path controls for the journaled driver, never runtime qualification."""
from importlib import import_module
import io
import json
import posixpath
import sys
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

r = import_module('surface.tests.host-ordering.algorithm.ablation.run_main')
e, c = r.e, r.c
REVISION, BUILD = '1' * 40, '2' * 40


class AblationMainRunner(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Only synthetic owned receipts go here; private state is external.
        (r.ROOT / '.local/object-model-research').mkdir(parents=True, exist_ok=True)

    def invoke(self, directory, failure=None, environment=None, actor_reply=None):
        objects = {name: format(i + 10, '040x') for i, name in enumerate(e.DEPENDENCIES)}
        calls = []
        def process(argv, **kwargs):
            args = list(map(str, argv)); calls.append((args, kwargs))
            if args[0] != 'git':
                if failure is not None: raise failure(args)
                if actor_reply is not None: return actor_reply(args, kwargs)
                return subprocess.CompletedProcess(args, 1, 'partial stdout', 'tool failed')
            request = args[1:]
            if request == ['rev-parse', 'HEAD']: text = REVISION + '\n'
            elif request[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
            elif request[0] in ('status', 'diff'): text = ''
            elif request[0] == 'check-ignore': text = request[1] + '\n'
            elif request[0] == 'show': text = c.frozen_text(request[1].split(':', 1)[1], request[1].split(':', 1)[0])
            else: text = objects[request[1].split(':', 1)[1]] + '\n'
            return subprocess.CompletedProcess(args, 0, text, '')
        output = directory / 'receipt'
        argv = ['--lake', '/test/lake', '--rustc', '/test/rustc', '--core-tools-built-from', BUILD,
                '--artifacts', str(output)]
        with (patch.object(r, 'run_process', side_effect=process),
              patch.object(r.shutil, 'which', side_effect=lambda value: '/test/' + Path(value).name),
              patch.dict(r.os.environ, environment or {}, clear=True), patch('sys.stderr', io.StringIO())):
            try: code = r.main(argv)
            except KeyboardInterrupt: code = 'interrupted'
        report = json.loads((output / 'report.json').read_text())
        recovered, sealed, torn = r.journal_api.recover_journal(output / 'report.journal.jsonl')
        self.assertEqual(report, recovered)
        self.assertTrue(sealed); self.assertFalse(torn)
        self.assertEqual(report['status'], 'failed')
        self.assertEqual(report['remaining_outputs'], [])
        return code, report, calls

    def test_complete_synthetic_driver_seals_only_after_last_consumer(self):
        fixture = import_module('surface.tests.component.test_ablation_main_receiver')
        frozen = e.contracts()
        objects = {name: format(i + 3, '040x') for i, name in enumerate(e.DEPENDENCIES)}
        tools = dict(python='/test/' + Path(sys.executable).name, lake='/test/lake',
                     rustc='/test/rustc', target='x86_64-unknown-linux-gnu')
        with tempfile.TemporaryDirectory(prefix='ablation-complete-', dir=r.ROOT / '.local/object-model-research') as temp:
            output = Path(temp) / 'receipt'
            relative = output.relative_to(r.ROOT).as_posix()
            specs = e.obligations(dict(tools=tools, native_backend="c"), frozen)
            index = 0
            cores = {}
            def normal(value):
                return str(value).replace(str(output), '$RUN_ROOT').replace(str(r.ROOT), '$VIVE_ROOT')
            def process(argv, **kwargs):
                nonlocal index
                args = list(map(str, argv))
                if args[0] == 'git':
                    request = args[1:]
                    if request == ['rev-parse', 'HEAD']: text = REVISION + '\n'
                    elif request[:2] == ['rev-parse', '--verify']: text = BUILD + '\n'
                    elif request[0] in ('status', 'diff'): text = ''
                    elif request[0] == 'check-ignore': text = request[1] + '\n'
                    elif request[0] == 'show': text = c.frozen_text(request[1].split(':', 1)[1], request[1].split(':', 1)[0])
                    else: text = objects[request[1].split(':', 1)[1]] + '\n'
                    return subprocess.CompletedProcess(args, 0, text, '')
                spec = specs[index]; index += 1
                self.assertEqual([normal(arg) for arg in args], spec['argv'])
                self.assertEqual(normal(kwargs['cwd']), spec['cwd'])
                self.assertEqual(kwargs['timeout'], spec['timeout'])
                kind, item, answer, text = spec['kind'], spec.get('unit'), None, ''
                if kind == 'lean': text = 'Lean (version synthetic)\n'
                elif kind == 'rust-version': text = 'rustc synthetic\nhost: ' + tools['target'] + '\n'
                elif kind == 'rust-cfg': text = 'target_pointer_width="64"\ntarget_os="linux"\n'
                elif kind == 'admit': text = 'checked synthetic\n'
                elif kind == 'provider': answer = dict(version=1, entry='$VIVE_ROOT/' + c.PROVIDER,
                    sources=[['$VIVE_ROOT/' + row['path'], row['text']] for row in c.provider_sources()], interface=fixture.interface())
                elif kind == 'check': answer = dict(status='checked', profile='scalar-0-readonly-host',
                    functions=13 if spec['arm'] in ('A2', 'A3') else 7, core_admission='not-run')
                elif kind in ('full-api', 'selected-api'): answer = e.expected_api(spec['arm'], kind == 'selected-api')
                elif kind == 'context': answer = e.expected_context(spec['arm'], frozen)
                elif kind == 'emit':
                    imported = posixpath.relpath(c.PROVIDER, relative + '/' + item['id'])
                    core = ('import ' + imported + '\nproc surface_export in val order:Order val index:Index '
                            'tag?:word payload?:word ok = tag payload err =\n  set tag 1\n  set payload 0\n  return ok\nend\n')
                    cores[item['id']] = core
                    (output / item['id'] / 'generated.vive').write_text(core)
                    (output / item['id'] / 'source-map.json').write_text(json.dumps(dict(source='source.vive',
                        mappings=[dict(core_line=3, line=1, column=1)])))
                elif kind == 'snapshot':
                    entry = '$RUN_ROOT/' + item['id'] + '/generated.vive'
                    answer = dict(version=1, entry=entry, sources=[[entry, cores[item['id']]],
                        *[['$VIVE_ROOT/' + row['path'], row['text']] for row in c.provider_sources()]], interface=fixture.interface(item))
                elif kind == 'reference':
                    tape = json.loads((output / item['id'] / 'inputs.json').read_text())
                    self.assertEqual(tape, e.reference_inputs(item))
                    answer = e.base.reference_expected(frozen['behavior'])
                elif kind == 'export': text = '// Synthetic Rust, not compiled.\n'
                elif kind == 'build':
                    self.assertEqual(list(output.rglob('*.bin')), [])
                    Path(args[-1]).write_bytes(b'synthetic binary')
                elif kind == 'native':
                    self.assertTrue(Path(args[0]).is_file())
                    answer = e.base.native_expected(spec['row'])
                if answer is not None: text = json.dumps(answer)
                return subprocess.CompletedProcess(args, 0, text, '')
            def git_read(*argv):
                if argv[:2] == ('rev-parse', '--verify'): return argv[2].removesuffix('^{commit}') + '\n'
                if argv[:1] == ('diff',): return ''
                return objects[argv[1].split(':', 1)[1]] + '\n'
            with (patch.object(r, 'run_process', side_effect=process),
                  patch.object(e.rt, 'git_read', side_effect=git_read),
                  patch.object(r.shutil, 'which', side_effect=lambda value: '/test/' + Path(value).name),
                  patch.object(r.retirement, 'active_consumers', return_value=[]),
                  patch.dict(r.os.environ, {}, clear=True), patch('sys.stdout', io.StringIO()),
                  patch('sys.stderr', io.StringIO())):
                self.assertEqual(r.main(['--lake', '/test/lake', '--rustc', '/test/rustc',
                    '--core-tools-built-from', BUILD, '--artifacts', str(output)]), 0,
                    (output / 'report.json').read_text()[-1000:] if (output / 'report.json').exists() else '')
            report = json.loads((output / 'report.json').read_text())
            state, sealed, torn = r.journal_api.recover_journal(output / 'report.journal.jsonl')
            self.assertEqual(report, state); self.assertTrue(sealed); self.assertFalse(torn)
            self.assertEqual(index, 979); self.assertEqual(len(report['cleanup']), 24)
            self.assertEqual(list(output.rglob('*.bin')), [])
            self.assertEqual(report['status'], e.PASSED)

    def test_timeout_retains_attempted_actor_and_collected_streams(self):
        with tempfile.TemporaryDirectory(prefix='ablation-timeout-', dir=r.ROOT / '.local/object-model-research') as temp:
            code, report, calls = self.invoke(Path(temp), lambda args: subprocess.TimeoutExpired(
                args, 30, output='partial stdout', stderr='partial stderr'))
        self.assertEqual(code, 1)
        self.assertEqual(len(report['commands']), 1)
        actor = report['commands'][0]
        self.assertEqual(actor['outcome'], 'TimeoutExpired')
        self.assertEqual((actor['stdout'], actor['stderr']), ('partial stdout', 'partial stderr'))
        self.assertEqual(calls[-1][1]['timeout'], 30)
        self.assertFalse(report['source_execution'])
        self.assertEqual(actor['protected_before'], actor['protected_after'])

    def test_interrupt_is_journaled_before_propagation(self):
        def interrupt(args):
            error = KeyboardInterrupt(); error.stdout = 'interrupted stdout'; error.stderr = 'interrupted stderr'
            return error
        with tempfile.TemporaryDirectory(prefix='ablation-interrupt-', dir=r.ROOT / '.local/object-model-research') as temp:
            code, report, _ = self.invoke(Path(temp), interrupt)
        self.assertEqual(code, 'interrupted')
        self.assertEqual(report['commands'][0]['outcome'], 'KeyboardInterrupt')
        self.assertEqual(report['commands'][0]['stdout'], 'interrupted stdout')

    def test_tool_failure_stops_before_any_source_execution(self):
        with tempfile.TemporaryDirectory(prefix='ablation-failure-', dir=r.ROOT / '.local/object-model-research') as temp:
            code, report, _ = self.invoke(Path(temp))
        self.assertEqual(code, 1)
        self.assertEqual(len(report['commands']), 1)
        self.assertEqual(report['commands'][0]['returncode'], 1)
        self.assertEqual(report['commands'][0]['stderr'], 'tool failed')
        self.assertFalse(report['source_execution'])
        self.assertFalse(report['native_execution'])

    def test_changed_source_directory_retains_successful_tool_streams(self):
        for change in ('extra-file', 'replaced-directory', 'crlf'):
            with self.subTest(change=change), tempfile.TemporaryDirectory(
                    prefix='ablation-source-shape-', dir=r.ROOT / '.local/object-model-research') as temp:
                directory = Path(temp)
                def reply(args, kwargs):
                    arm = directory / 'receipt/sources/A0'
                    if change == 'extra-file': (arm / 'extra.vive').write_text('module extra;\n')
                    elif change == 'crlf':
                        source = arm / 'source.vive'; source.write_bytes(source.read_bytes().replace(b'\n', b'\r\n'))
                    else:
                        moved = arm.with_name('moved'); arm.rename(moved); arm.symlink_to(moved.name, target_is_directory=True)
                    return subprocess.CompletedProcess(args, 0, 'Lean (version synthetic)\n', '')
                code, report, _ = self.invoke(directory, actor_reply=reply)
                self.assertEqual(code, 1)
                actor = report['commands'][0]
                self.assertEqual(actor['returncode'], 0)
                self.assertEqual(actor['stdout'], 'Lean (version synthetic)\n')
                self.assertIn('UTF-8/newline bytes changed' if change == 'crlf' else 'inventory changed', actor['protected_after_error'])
                self.assertFalse(report['source_execution'])

    def test_unsupported_environment_refuses_before_first_actor(self):
        with tempfile.TemporaryDirectory(prefix='ablation-env-', dir=r.ROOT / '.local/object-model-research') as temp:
            code, report, calls = self.invoke(Path(temp), environment={'VIVE_LOOP_PROFILE': 'count'})
        self.assertEqual(code, 1)
        self.assertEqual(report['commands'], [])
        self.assertEqual(calls, [])
        self.assertIn('unset VIVE_LOOP_PROFILE', report['error'])


if __name__ == '__main__': unittest.main()
