"""Prerequisite launch barriers; every subprocess and prior-file read is fake."""
from importlib import import_module
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tests.fixtures.receipts import frozen_sources

h = import_module('surface.tests.component.test_ablation_controlled_receiver')
r = import_module('surface.tests.host-ordering.algorithm.ablation.run_controlled')
e = h.e


class ControlledLaunchBarriers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pins = r.c.receipt_freezes({"native_backend": "c"})
        inputs = ((name, r.c.frozen_text(name, pin)) for name, pin in pins.items())
        cls.enterClassContext(frozen_sources(r, inputs=inputs))
        (r.ROOT / ".local/object-model-research").mkdir()

    def test_prerequisite_and_fresh_identity_stop_before_provider_execution(self):
        for case in ('changed-shared-object', 'changed-tool-identity'):
            with self.subTest(case=case), tempfile.TemporaryDirectory(
                    prefix='ablation-launch-barrier-', dir=r.ROOT / '.local/object-model-research') as temp:
                directory = Path(temp); output = directory / 'receipt'
                prior = h.mh.transcript(); prior_file = directory / 'prior.json'
                prior_file.write_text(json.dumps(prior))
                objects = dict(h.OBJECTS)
                if case == 'changed-shared-object': objects['surface/compiler'] = 'a' * 40
                language_calls = []
                def process(argv, **kwargs):
                    args = list(map(str, argv))
                    if args[0] == 'git':
                        request = args[1:]
                        if request == ['rev-parse', 'HEAD']: text = h.REVISION + '\n'
                        elif request[:2] == ['rev-parse', '--verify']: text = h.BUILD + '\n'
                        elif request[0] in ('status', 'diff'): text = ''
                        elif request[0] == 'check-ignore': text = request[1] + '\n'
                        elif request[0] == 'show': text = e.c.frozen_text(request[1].split(':', 1)[1], request[1].split(':', 1)[0])
                        else: text = objects[request[1].split(':', 1)[1]] + '\n'
                        return subprocess.CompletedProcess(args, 0, text, '')
                    language_calls.append(args)
                    self.assertEqual(args[-2:], ['lean', '--version'])
                    return subprocess.CompletedProcess(args, 0, 'Lean (version changed)\n', '')
                with (patch.object(r, 'run_process', side_effect=process),
                      patch.object(e.rt, 'git_read', side_effect=h.synthetic_git),
                      patch.object(r, 'verify_main_files') as verify_files,
                      patch.object(r.shutil, 'which', side_effect=lambda value: '/synthetic/python' if value == r.sys.executable else '/synthetic/' + Path(value).name),
                      patch.dict(r.os.environ, {}, clear=True), patch('sys.stderr', io.StringIO())):
                    self.assertEqual(r.main(['--artifacts', str(output), '--main-report', str(prior_file),
                        '--lake', '/synthetic/lake', '--rustc', '/synthetic/rustc',
                        '--core-tools-built-from', h.BUILD]), 1)
                    if case == 'changed-shared-object': verify_files.assert_not_called()
                    else: self.assertEqual(verify_files.call_count, 1, json.loads((output / 'report.json').read_text())['error'])
                report = json.loads((output / 'report.json').read_text())
                self.assertEqual(report['status'], 'failed')
                self.assertFalse(report['source_execution']); self.assertFalse(report['native_execution'])
                self.assertEqual(report['artifacts'], [])
                if case == 'changed-shared-object':
                    self.assertEqual(language_calls, [])
                    self.assertIn('changed Main36 exercised dependency', report['error'])
                else:
                    self.assertEqual(len(language_calls), 1)
                    self.assertEqual(report['commands'][0]['stdout'], 'Lean (version changed)\n')
                    self.assertIn('fresh tool identity differs', report['error'])

    def test_fake_process_failure_retains_partial_streams_without_running_tools(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-ablation-controlled-', dir=r.ROOT / '.local/object-model-research') as directory:
            output = Path(directory) / 'run'
            error = subprocess.TimeoutExpired(['git'], 30, output='partial output', stderr='partial error')
            with patch.object(r, 'run_process', side_effect=error), patch('sys.stderr', new_callable=io.StringIO):
                result = r.main(['--artifacts', str(output), '--main-report', str(Path(directory) / 'missing.json'),
                    '--lake', '/synthetic/lake', '--core-tools-built-from', h.BUILD])
            report = json.loads((output / 'report.json').read_text())
            self.assertEqual(result, 1); self.assertEqual(report['status'], 'failed')
            self.assertEqual(report['commands'], [])
            self.assertEqual(report['git_commands'][0]['stdout'], 'partial output')
            self.assertEqual(report['git_commands'][0]['stderr'], 'partial error')
            self.assertEqual(report['git_commands'][0]['outcome'], 'TimeoutExpired')

    def test_prior_retained_newline_changes_are_not_normalized_away(self):
        with tempfile.TemporaryDirectory(prefix='synthetic-ablation-prior-', dir=r.ROOT / '.local/object-model-research') as directory:
            root = Path(directory); path = root / 'source.vive'
            path.write_bytes(b'line\r\n'); path.chmod(0o644)
            receipt = dict(artifacts_relative=root.relative_to(r.ROOT).as_posix(), artifacts=[], source_files=[],
                protection={'$RUN_ROOT/source.vive': dict(mode='0644', text='line\n')})
            with self.assertRaises(ValueError): r.verify_main_files(receipt)


if __name__ == '__main__': unittest.main()
