"""Package callable headers reuse checked definitions without returning their bodies."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/queries/package-signatures'


class PackageSignatures(unittest.TestCase):
    def projection(self, request, folder, expected=0):
        source, output = folder / 'request.json', folder / 'report.json'
        source.write_text(json.dumps(request))
        output.unlink(missing_ok=True)
        run = subprocess.run([ROOT / 'core/.lake/build/bin/packageCore', 'signature', source, output],
            capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        return json.loads(output.read_text()) if expected == 0 else run.stderr

    def invoke(self, folder, action, package, *extra, expected=0):
        run = subprocess.run([ROOT / 'vive', 'package', action, package, '--cache', folder / 'cache',
            '--cc', '/usr/bin/cc', *extra], env=dict(os.environ,
                VIVE_PACKAGE_CORE=str(ROOT / 'core/.lake/build/bin/packageCore')),
            capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
        return json.loads(run.stdout) if expected == 0 else run.stderr

    def test_frozen_reports_selection_private_finalizers_and_Core_only_scope(self):
        request = json.loads((PACKET / 'HEADER.json').read_text())
        expected = json.loads((PACKET / 'EXPECTED.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary)
            self.assertEqual(self.projection(request, folder), expected)
            for row in expected['signatures']:
                selected = dict(request, entry=row['name'])
                self.assertEqual(self.projection(selected, folder), {'signatures': [row]})
            for entry, code in [('extrema.retire', 'S_VISIBILITY'),
                                ('extrema.missing', 'S_SIGNATURE'), ('maximum', 'S_SIGNATURE')]:
                with self.subTest(entry=entry):
                    self.assertIn(code, self.projection(dict(request, entry=entry), folder, 1))
            public_flag = copy.deepcopy(request)
            public_flag['logical']['scheme_library@1/extrema']['privateFinalizers'][0]['public'] = True
            self.assertEqual(self.projection(public_flag, folder), expected)
            self.assertIn('S_VISIBILITY', self.projection(dict(public_flag, entry='extrema.retire'), folder, 1))
            raw = copy.deepcopy(request)
            raw['logical']['scheme_library@1/extrema']['core']['raw'] = 'physical_sentinel'
            self.assertIn('S_UNSUPPORTED', self.projection(dict(raw, entry='extrema.raw'), folder, 1))

    def test_required_definitions_are_validated_before_selecting_an_ordinary_row(self):
        original = json.loads((PACKET / 'HEADER.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary)
            for mutation in ('origin', 'name', 'source', 'missing', 'key'):
                with self.subTest(mutation=mutation):
                    request = copy.deepcopy(original)
                    request['entry'] = 'extrema.choose'
                    module = request['logical']['scheme_library@1/extrema']
                    row = module['sourceSchemes'][0]
                    if mutation == 'origin': row['origin'] = 'other@1/extrema'
                    elif mutation == 'name': row['name'] = 'renamed'
                    elif mutation == 'source':
                        row['source'] = 'module extrema; pub maximum[T](a:T,b:T)->T { return missing; }'
                    elif mutation == 'missing': del row['source']
                    else: request['logical'] = {'other@1/extrema': module}
                    self.projection(request, folder, 1)

    def test_source_and_root_artifact_queries_match_after_source_removal(self):
        expected = json.loads((PACKET / 'EXPECTED.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            folder = Path(temporary)
            library = folder / 'library'
            library.mkdir()
            source = library / 'source.vive'
            original = (PACKET / 'source.vive').read_text()
            source.write_text(original)
            (library / 'vive.toml').write_text('[package]\nname="scheme_library"\nversion="1"\n'
                '[[module]]\nname="extrema"\nsurface=["source.vive"]\n')
            self.assertEqual(self.invoke(folder, 'signature', library), expected)
            for row in expected['signatures']:
                self.assertEqual(self.invoke(folder, 'signature', library, '--entry', row['name']),
                                 {'signatures': [row]})
            archive = folder / 'library.vpkg'
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            source.unlink()
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)
            self.assertIn('S_SIGNATURE', self.invoke(folder, 'signature', archive,
                '--entry', 'extrema.missing', expected=1))
            # A new body is checked through the same source and artifact cache paths.
            source.write_text(original.replace('if a < b', 'if a > b', 1))
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            source.unlink()
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)
            source.write_text(original)
            self.invoke(folder, 'pack', library, '--no-summaries', '-o', archive)
            shutil.rmtree(library)
            self.assertEqual(self.invoke(folder, 'signature', archive), expected)


if __name__ == '__main__':
    unittest.main()
