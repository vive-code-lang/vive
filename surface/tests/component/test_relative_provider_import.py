"""Resolve authored paths and refresh checked provider imports."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.component.test_provider_export_groups import FIXTURE, library
from surface.tools.native_frontend import BINARY, Diagnostic, request


class RelativeProviderImport(unittest.TestCase):
    def test_source_capture_cannot_authorize_an_invalid_body_or_private_name(self):
        with tempfile.TemporaryDirectory() as directory:
            provider = Path(directory) / 'provider.vive'
            provider.write_text('proc mix in val n:word out?:word ok n out err n\n  return ok\nend\n')
            self.assertNotIn('interface', request('provider-sources', path=provider))
            with self.assertRaises(Diagnostic) as caught:
                request('provider-snapshot', path=provider)
            self.assertEqual(caught.exception.code, 'S_CORE_REJECTED')
            provider.write_text('private fn hidden(val n:word) -> out:word\n  return n\n'
                                'fn mix(val n:word) -> out:word\n  return n\n')
            for within in (False, True, False):
                answer = request('provider-interface', path=provider, within=within)
                names = {row['name'] for row in answer['procedures']}
                self.assertEqual(names, {'mix', 'hidden'} if within else {'mix'})

    def test_same_server_rechecks_redirects_between_loaded_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            provider = root / 'provider.vive'
            provider.write_text('import left.vive as left\nimport right.vive as right\n'
                                'import selected.vive as selected\n'
                                'proc mix in val n:word answer?:word ok n answer err n\n'
                                '  call selected.pick n answer ?\n  return ok\nend\n')
            left, right, selected = (root / f'{name}.vive' for name in ('left', 'right', 'selected'))
            left.write_text('module left; pub fn pick(val n:word)->answer:word { answer = n; }')
            right.write_text('module right; pub fn pick(val n:word)->answer:bool { answer = true; }')
            selected.symlink_to(left)
            fields = dict(path=FIXTURE / 'source.vive', provider=provider)
            before = request('check', **fields)
            selected.unlink()
            selected.symlink_to(right)
            with self.assertRaisesRegex(Diagnostic, 'expected bool, found word'):
                request('check', **fields)
            right.write_text('module right; pub fn pick(val n:word)->answer:word { answer = 7; }')
            self.assertEqual(request('check', **fields), before)

    def test_relative_absolute_and_symlink_provider_imports(self):
        projection = library()
        with tempfile.TemporaryDirectory(prefix='vive-relative-provider-') as temporary:
            root = Path(temporary).resolve()
            current = root/'caller'
            current.mkdir()
            output = root/'output'/'nested'
            output.mkdir(parents=True)
            provider = current/'provider.vive'
            provider.write_text((FIXTURE/'provider/root.vive').read_text())
            alias = current/'provider-alias.vive'
            alias.symlink_to(provider.name)
            source = current/'source.vive'
            source.write_text((FIXTURE/'source.vive').read_text())
            requests = [dict(operation='emit-core-export', path=str(source), entry='run',
                             provider=requested, providerInterface=projection.interface,
                             providerOptions=projection.options, outputDir=str(output))
                        for requested in [provider.name, str(provider), alias.name]]
            run = subprocess.run([str(BINARY), 'serve'], cwd=current,
                                 input=''.join(json.dumps(r)+'\n' for r in requests),
                                 capture_output=True, text=True, timeout=30)
            self.assertEqual(run.returncode, 0, run.stderr)
            answers = [json.loads(line) for line in run.stdout.splitlines()]
            self.assertEqual(len(answers), 3)
            imports = []
            for answer in answers:
                self.assertIn('result', answer, answer)
                imports.append(next(line.removeprefix('import ') for line in
                                    answer['result']['core'].splitlines() if line.startswith('import ')))
            # Literal relative spellings selected independently of the exporter.
            self.assertEqual(imports, ['../../caller/provider.vive',
                                       '../../caller/provider.vive',
                                       '../../caller/provider-alias.vive'])
            self.assertEqual([(output/name).resolve() for name in imports], [provider]*3)
            self.assertTrue(alias.is_symlink())


if __name__ == '__main__':
    unittest.main()
