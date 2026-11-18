"""Required generic definitions cross a package archive without producer source."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/inference/package-numeric-schemes'


class PackageNumericSchemes(unittest.TestCase):
    def invoke(self, root, action, graph, *extra, expected=0):
        result = subprocess.run([ROOT / 'vive', 'package', action, graph,
            '--cache', root / 'cache', '--cc', '/usr/bin/cc', *extra],
            env=dict(os.environ, VIVE_PACKAGE_CORE=str(ROOT / 'core/.lake/build/bin/packageCore'),
                     PYTHONDONTWRITEBYTECODE='1'), capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_zero_demand_definition_survives_archive_without_optional_summaries(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET / 'library', root / 'library')
            for name in ('client_count', 'client_byte'):
                shutil.copytree(PACKET / name, root / name)
            producer = root / 'library'
            self.invoke(root, 'check', producer)
            api = json.loads(self.invoke(root, 'interface', producer).stdout)
            module = api['modules']['scheme_library@1/extrema']
            self.assertEqual(module['functions'], [])
            self.assertEqual(len(module['sourceSchemes']), 1)
            scheme = module['sourceSchemes'][0]
            self.assertEqual((scheme['name'], scheme['origin']), ('maximum', 'scheme_library@1/extrema'))
            self.assertIn('pub maximum[T]', scheme['source'])
            self.invoke(root, 'pack', producer, '--no-summaries', '-o', root / 'scheme-library.vpkg')
            shutil.rmtree(producer)
            self.assertFalse(producer.exists())
            for row in json.loads((PACKET / 'EXPECTED.json').read_text())['ordinary_histories'][:5]:
                folder = 'client_byte' if row['id'].startswith('byte-') else 'client_count'
                # Frozen identities are owner.module.member; CLI selects module.member.
                entry = row['entry'].split('.', 1)[1]
                for _ in range(2):
                    actual = json.loads(self.invoke(root, 'run', root / folder, '--entry', entry,
                        '--inputs', *map(str, row['inputs'])).stdout)
                    self.assertEqual(actual, {'status': 'ok', 'result': row['words'][0]})

    def test_zero_argument_scheme_uses_the_explicit_caller_contract(self):
        row = json.loads((PACKET / 'ZERO.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'vive.toml').write_text('[package]\nname="zero_scheme"\nversion="1"\n'
                '[[module]]\nname="zero_scheme"\nsurface=["source.vive"]\n'
                '[exports]\n"zero_scheme.run"="vive_zero_scheme"\n')
            for treatment in ('control', 'candidate'):
                (root / 'source.vive').write_text(row[treatment])
                actual = json.loads(self.invoke(root, 'run', root,
                    '--entry', row['entry']).stdout)
                self.assertEqual(actual, row['expected'])

    def test_required_definition_codec_and_zero_demand_refusals(self):
        lake = lake_for(ROOT / 'core', None)
        result = subprocess.run([lake, '-d', ROOT / 'core', 'env', 'lean', '--run',
            PACKET / 'Codec.lean'], capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('package scheme codec controls: passed', result.stdout)

    def test_non_all_T_and_free_helper_definitions_refuse_without_any_demand(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET / 'library', root / 'library')
            path = root / 'library/source.vive'
            for name in ('non-all-T', 'free-helper', 'with-effect'):
                with self.subTest(name=name):
                    path.write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.invoke(root, 'check', path.parent, expected=1)


if __name__ == '__main__':
    unittest.main()
