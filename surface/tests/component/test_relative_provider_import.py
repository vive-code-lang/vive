"""Resolve authored paths and refresh checked provider imports."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.component.test_provider_export_groups import FIXTURE
from surface.tools.native_frontend import BINARY, Diagnostic, request


class RelativeProviderImport(unittest.TestCase):
    def test_source_capture_cannot_authorize_an_invalid_body_or_private_name(self):
        with tempfile.TemporaryDirectory() as directory:
            provider = Path(directory) / 'provider.vive'
            provider.write_text('pub fn mix(n:word):word => unknown\n')
            self.assertNotIn('interface', request('provider-sources', path=provider))
            with self.assertRaises(Diagnostic) as caught:
                request('provider-snapshot', path=provider)
            self.assertEqual(caught.exception.code, 'S_NAME')
            self.assertEqual(caught.exception.record()['phase'], 'core-declarations')
            self.assertEqual(caught.exception.token.text, 'unknown')
            provider.write_text('fn hidden(n:word):word\n  return n\n'
                                'pub fn mix(n:word):word\n  return n\n')
            for within in (False, True, False):
                answer = request('provider-interface', path=provider, within=within)
                names = {row['name'] for row in answer['procedures']}
                self.assertEqual(names, {'mix', 'hidden'} if within else {'mix'})

    def test_provider_snapshots_follow_the_template_reads_in_the_loaded_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'prices.vive').write_text("""codes Price = Fee3=31 Fee5=41
codes Items columns low high:u8
  Sale 3 5
fragment PriceAt(place dst,syntax item,syntax field)
  dst = word(Price::Fee{({item}.{field})})
pub fragment Quote(place dst,syntax field)
  expand PriceAt(dst,Items::Sale,field)
""")
            file = root / 'quote.vive'
            file.write_text('import prices (Quote)\npub fn price() -> dst:word\n  expand Quote(dst,low)\n')
            self.assertNotIn('interface', request('provider-sources', path=file))
            try:
                run = request('run', path=file, entry='price')
            except Diagnostic as error:
                self.assertIn('current public report', error.message)
                with self.assertRaisesRegex(Diagnostic, 'current public report'):
                    request('provider-snapshot', path=file)
            else:
                self.assertEqual(run['observation']['result'], 31)
                public = request('provider-snapshot', path=file)['interface']
                self.assertIn('price', [proc['name'] for proc in public['procedures']])

    def test_same_named_external_providers_keep_distinct_type_names(self):
        files = {}
        for name, ty in [('left', 'word'), ('right', 'u8')]:
            files[f'{name}/provider.vive'] = (f'pub record Ticket key:{ty} derive copy forget\n'
                                             f'pub fn {name}(x:{ty}):Ticket => Ticket(x)')
        fields = dict(path='root.vive', source='import proc left\nimport proc right', files=files)
        rows = request('signature', providerFiles=list(files), **fields)['signatures']
        self.assertEqual({row['name']: row['success'][0]['type'] for row in rows},
                         {'left': 'left/provider.vive::Ticket', 'right': 'right/provider.vive::Ticket'})
        self.assertEqual(request('signature', providerFiles=list(reversed(files)), **fields)['signatures'], rows)

    def test_same_server_rechecks_redirects_between_loaded_imports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            provider = root / 'provider.vive'
            provider.write_text('import "left.vive", "right.vive", "selected.vive"\n'
                                'pub fn mix(n:word):word => selected.pick(n)\n')
            left, right, selected = (root / f'{name}.vive' for name in ('left', 'right', 'selected'))
            left.write_text('pub fn pick(n:word):word => n\n')
            right.write_text('pub fn pick(n:word):word => 7\n')
            for target, value in ((left, 4), (right, 7), (left, 4)):
                selected.unlink(missing_ok=True)
                selected.symlink_to(target)
                result = request('run', path=FIXTURE / 'source.vive', providerFiles=[provider],
                                 entry='run', inputs=[4])
                self.assertEqual(result['observation'], dict(status='ok', result=value))

    def test_relative_absolute_and_symlink_provider_imports(self):
        with tempfile.TemporaryDirectory(prefix='vive-relative-provider-') as temporary:
            root = Path(temporary).resolve()
            current = root/'caller'
            shutil.copytree(FIXTURE / "provider", current)
            output = root/'output'/'nested'
            output.mkdir(parents=True)
            provider = current / 'root.vive'
            alias = current/'provider-alias.vive'
            alias.symlink_to(provider.name)
            source = current/'source.vive'
            source.write_text((FIXTURE/'source.vive').read_text())
            requests = [dict(operation='emit-core-export', path=str(source), entry='run',
                             providerFiles=[requested], outputDir=str(output))
                        for requested in [provider.name, str(provider), alias.name]]
            run = subprocess.run([str(BINARY), 'serve'], cwd=current,
                                 input=''.join(json.dumps(r)+'\n' for r in requests),
                                 capture_output=True, text=True, timeout=30)
            self.assertEqual(run.returncode, 0, run.stderr)
            answers = [json.loads(line) for line in run.stdout.splitlines()]
            self.assertEqual(len(answers), 3)
            for answer in answers:
                self.assertIn('result', answer, answer)
                product = answer['result']
                call = request('run', source=product['core'], path=output / 'worker.vive',
                               entry=product['core_entry'], inputs=[1])
                self.assertEqual(call['observation'], dict(status='ok', result=44))
            self.assertTrue(alias.is_symlink())
