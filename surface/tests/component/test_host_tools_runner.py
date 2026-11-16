"""Exercise host-tools failure retention and artifact tampering without compilers."""
from contextlib import redirect_stderr
from importlib import import_module
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

runner = import_module('surface.tests.host-ordering.run_source_tools')


class HostToolsOrchestration(unittest.TestCase):
    def fixture(self, root):
        directory = root / 'units/history/original/inline'
        directory.mkdir(parents=True)
        artifact = dict(id='history/original/inline', core='test Core\n', rust='test Rust\n',
                        observer='test observer\n', map={'source': 'source.vive'}, inputs=[{'id': 'literal'}])
        for name, key in (('generated.vive', 'core'), ('generated.rs', 'rust'), ('observer.rs', 'observer')):
            (directory / name).write_text(artifact[key])
        for name, key in (('source-map.json', 'map'), ('reference-inputs.json', 'inputs')):
            (directory / name).write_text(json.dumps(artifact[key]))
        return directory, artifact

    def test_all_five_retained_input_roles_are_verified(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            _, artifact = self.fixture(root)
            runner.verify_artifacts(root, [artifact], str)

    def test_late_changes_and_symlink_substitution_refuse(self):
        for name in ('generated.vive', 'generated.rs', 'observer.rs', 'source-map.json', 'reference-inputs.json'):
            for alteration in ('bytes', 'symlink'):
                with self.subTest(name=name, alteration=alteration), tempfile.TemporaryDirectory() as temporary:
                    root = Path(temporary)
                    directory, artifact = self.fixture(root)
                    path = directory / name
                    if alteration == 'bytes':
                        path.write_text('{}' if path.suffix == '.json' else 'changed\n')
                    else:
                        target = directory / 'equal-copy'
                        path.rename(target)
                        path.symlink_to(target.name)
                    with self.assertRaises(ValueError):
                        runner.verify_artifacts(root, [artifact], str)

    def test_startup_failure_and_interruption_preserve_partial_streams(self):
        for error in (OSError('synthetic startup failure'), KeyboardInterrupt('synthetic interrupt')):
            error.stdout, error.stderr = 'partial stdout\n', 'partial stderr\n'
            with self.subTest(error=type(error).__name__), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary).resolve()
                out = root / '.local/attempt'
                argv = ['runner', '--lake', '/synthetic/lake', '--core-tools-built-from', '1' * 40, '--artifacts', str(out)]
                with patch.object(runner, 'ROOT', root), patch.object(runner.sys, 'argv', argv), \
                     patch.object(runner, 'run_process', side_effect=error) as process, \
                     patch.dict(runner.os.environ, {}, clear=True), redirect_stderr(io.StringIO()):
                    if isinstance(error, KeyboardInterrupt):
                        with self.assertRaises(KeyboardInterrupt):
                            runner.main()
                    else:
                        self.assertEqual(runner.main(), 1)
                data = json.loads((out / 'report.json').read_text())
                self.assertEqual(data['status'], 'failed')
                self.assertEqual(data['commands'], [])
                row = data['git_commands'][0]
                self.assertEqual((row['outcome'], row['stdout'], row['stderr']),
                                 (type(error).__name__, 'partial stdout\n', 'partial stderr\n'))
                self.assertEqual(process.call_args.kwargs['env']['RUSTUP_AUTO_INSTALL'], '0')


if __name__ == '__main__':
    unittest.main()
