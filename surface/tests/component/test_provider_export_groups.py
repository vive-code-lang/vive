"""Replay callable exports with externally selected lexical providers."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import request

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / 'surface/tests/build/library-provider'


class ProviderExportGroups(unittest.TestCase):
    def test_separate_and_bundled_exports_retain_both_provider_scopes(self):
        source = FIXTURE.parent / 'library-provider-group/source.vive'
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'group'
            subprocess.check_output([ROOT / 'vive', 'emit-core-exports', source, '--bundle',
                '--core-library', FIXTURE / 'provider/root.vive', '--entry', 'run', '--entry', 'raw',
                '--output-dir', output])
            manifest = json.loads((output / 'manifest.json').read_text())
            for row, expected in zip(manifest['entries'], (44, [0, 44]), strict=True):
                for module in (row['core'], manifest['core_module']):
                    observed = request('run', path=output / module, entry=row['core_entry'], inputs=[1])
                    self.assertEqual(observed['observation'], dict(status='ok', result=expected))

    def test_repeated_providers_survive_single_and_bundled_exports(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'first.vive').write_text('pub fn add(n:word):word => n + 7\n')
            (root / 'second.vive').write_text('pub fn twice(n:word):word => n * 2\n')
            (root / 'client.vive').write_text("""import proc add
import proc twice
pub fn main():word
  if try invoke add(10, x)
    if try invoke twice(x, y)
      return y
  return 0
""")
            args = ['client.vive', '--core-library', 'first.vive', '--core-library', 'second.vive']
            core = subprocess.check_output([ROOT / 'vive', 'emit-core-export', *args], cwd=root, text=True)
            observed = request('run', path=root / 'again.vive', source=core)
            self.assertEqual(observed['observation'], dict(status='ok', result=34))
            subprocess.check_output([ROOT / 'vive', 'emit-core-exports', *args, '--entry', 'main',
                                     '--bundle', '--output-dir', 'group'], cwd=root)
            observed = request('run', path=root / 'group/exports.vive', entry='bundle_entry_0')
            self.assertEqual(observed['observation'], dict(status='ok', result=34))

    def test_external_public_names_stay_in_their_original_module(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            provider = root / 'provider (1) #test.vive'
            worker = root / 'say "hello".vive'
            worker.write_text('pub fn run(n:word):word => n + 10\n')
            provider.write_text(f'pub import {json.dumps(worker.name)} as worker (run as mix)\n'
                                'pub fn run(n:word):word => n + 7\n')
            emitted = request('emit-core-export', path=FIXTURE / 'source.vive', entry='run',
                              providerFiles=[provider], outputDir=root)
            observed = request('run', path=root / 'export.vive', source=emitted['core'],
                               entry=emitted['core_entry'], inputs=[1])
            self.assertEqual(observed['observation'], dict(status='ok', result=11))
