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

    def test_packed_lane_scheme_specializes_from_a_required_definition(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count'):
                shutil.copytree(PACKET / name, root / name)
            library, client = root / 'library', root / 'client_count'
            (library / 'source.vive').write_text('module extrema; '
                'pub twice[T](x:T)->T { return lane.add(x,x,8); }')
            (client / 'source.vive').write_text('module client; import scheme_library.extrema as e; '
                'pub domain Word=0..18446744073709551615; pub run(x:Word)->Word { return e.twice(x); }')
            self.invoke(root, 'pack', library, '--no-summaries', '-o', root / 'scheme-library.vpkg')
            shutil.rmtree(library)
            result = self.invoke(root, 'run', client, '--entry', 'client.run', '--inputs', '255')
            self.assertEqual(json.loads(result.stdout), {'status': 'ok', 'result': 254})

    def test_fixed_width_scheme_accepts_a_full_word_promise_and_archived_byte_request(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count'):
                shutil.copytree(PACKET / name, root / name)
            library, client = root / 'library', root / 'client_count'
            source = library / 'source.vive'
            source.write_text('module extrema; pub twice[T](x:T)->T => x +% x;')
            promised = json.loads(self.invoke(root, 'contract', library).stdout)
            promised['extrema.twice']['numeric'] = dict(unsigned=True, lowerAtMost=0, upperAtLeast=2**64-1)
            (library / 'promises.json').write_text(json.dumps(promised))
            manifest = library / 'vive.toml'
            manifest.write_text(manifest.read_text().replace('[package]', '[package]\ncontract="promises.json"'))
            self.invoke(root, 'pack', library, '--no-summaries', '-o', root / 'scheme-library.vpkg')
            shutil.rmtree(library)
            (client / 'source.vive').write_text('module client; import scheme_library.extrema as e; '
                                                'pub run(x:u8)->u8 => e.twice(x);')
            result = self.invoke(root, 'run', client, '--entry', 'client.run', '--inputs', '255')
            self.assertEqual(json.loads(result.stdout), {'status': 'ok', 'result': 254})

    def test_archived_bounds_preserve_type_identity(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            library = shutil.copytree(PACKET / 'library', root / 'library')
            client = shutil.copytree(PACKET / 'client_count', root / 'client')
            source = library / 'source.vive'
            source.write_text('module extrema; domain u8 = 0..4; '
                              'pub maximum[T](a b:T)->T => u8.max;')
            refusal = self.invoke(root, 'check', library, expected=1)
            self.assertIn('nominal type u8', refusal.stderr)

            source.write_text('module extrema; pub maximum[T](a b:T)->T => T.max;')
            self.invoke(root, 'pack', library, '--no-summaries', '-o', root / 'scheme-library.vpkg')
            shutil.rmtree(library)
            result = self.invoke(root, 'run', client, '--entry', 'client.run', '--inputs', '3', '5')
            self.assertEqual(json.loads(result.stdout), {'status': 'ok', 'result': 9})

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

    def test_equal_range_nominals_and_private_schemes_do_not_cross_authority(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count'):
                shutil.copytree(PACKET / name, root / name)
            library, client = root / 'library', root / 'client_count'
            self.invoke(root, 'pack', library, '--no-summaries', '-o', root / 'scheme-library.vpkg')
            self.invoke(root, 'check', client)
            (client / 'source.vive').write_bytes((PACKET / 'controls/mixed-nominals.vive').read_bytes())
            refused = self.invoke(root, 'check', client, expected=1)
            self.assertIn('S_TYPE', refused.stderr)
            visibility = json.loads((PACKET / 'VISIBILITY.json').read_text())
            (library / 'source.vive').write_text(visibility['library'])
            self.invoke(root, 'pack', library, '--body', '*', '-o', root / 'scheme-library.vpkg')
            shutil.rmtree(library)
            (client / 'source.vive').write_text(visibility['control'])
            actual = json.loads(self.invoke(root, 'run', client, '--entry', 'client.run',
                '--inputs', *map(str, visibility['inputs'])).stdout)
            self.assertEqual(actual, visibility['expected_control'])
            (client / 'source.vive').write_text(visibility['candidate'])
            refused = self.invoke(root, 'check', client, expected=visibility['candidate_exit'])
            self.assertIn('maximum', refused.stderr)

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

    def test_open_numeric_contract_rejects_stronger_demands_without_a_caller(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for folder in ('library', 'client_count', 'client_byte'):
                shutil.copytree(PACKET / folder, root / folder)
            library = root / 'library'
            source = library / 'source.vive'

            def body(text):
                source.write_text('module extrema; pub maximum[T](a:T,b:T)->T { ' + text + ' }')

            def contract():
                return json.loads(self.invoke(root, 'contract', library).stdout)

            body('return true;')
            self.assertIn("numeric parameter 'T'", self.invoke(root, 'check', library, expected=1).stderr)
            body('return -a + lane.add(b,b,8);')
            self.assertIn('no numeric domain', self.invoke(root, 'check', library, expected=1).stderr)
            body('return -a +% b;')
            self.assertEqual(contract()['extrema.maximum']['numeric']['lowerAtMost'], -1)
            body('return -9223372036854775808 | 1;')
            signed = contract()['extrema.maximum']['numeric']
            self.assertEqual(signed['lowerAtMost'], 1 - 2**63)
            body('return a +% b;')
            fixed = contract()
            self.assertEqual(fixed['extrema.maximum']['numeric'],
                             dict(unsigned=False, lowerAtMost=None, upperAtLeast=None, fixedWidth=True))

            body('if a < b { return 2; } return 7;')
            promised = contract()
            self.assertEqual(promised['extrema.maximum']['numeric'],
                             dict(unsigned=False, lowerAtMost=2, upperAtLeast=7))
            lock = library / 'promises.json'
            lock.write_text(json.dumps(promised))
            manifest = library / 'vive.toml'
            manifest.write_text(manifest.read_text().replace('[package]', '[package]\ncontract="promises.json"'))

            body('return a +% b;')
            self.assertIn('maximum.numeric now needs', self.invoke(root, 'check', library, expected=1).stderr)
            lock.write_text(json.dumps(fixed))
            body('return 0;')
            self.invoke(root, 'check', library)
            body('return 128;')
            self.assertIn('maximum.numeric now needs', self.invoke(root, 'check', library, expected=1).stderr)
            lock.write_text(json.dumps(promised))

            # Every domain containing 2 and 7 contains 4. The operand 100
            # only has to fit the carrier, even in a narrow domain.
            body('if a < 100 { return 4; } return a;')
            self.invoke(root, 'check', library)
            body('return 42;')
            self.assertIn('maximum.numeric now needs', self.invoke(root, 'check', library, expected=1).stderr)
            lock.write_text(json.dumps(contract()))
            archive = root / 'scheme-library.vpkg'
            self.invoke(root, 'pack', library, '--no-summaries', '-o', archive)
            shutil.rmtree(library)
            actual = json.loads(self.invoke(root, 'run', root / 'client_byte',
                                            '--entry', 'client.run', '--inputs', '2', '5').stdout)
            self.assertEqual(actual, {'status': 'ok', 'result': 42})
            self.assertIn('S_CONSTANT', self.invoke(root, 'check', root / 'client_count', expected=1).stderr)

    def test_standard_order_archive_keeps_signed_and_unsigned_callers(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            lib = root / 'library'
            lib.mkdir()
            (lib / 'vive.toml').write_text('[package]\nname="orders"\nversion="1"\n'
                '[[module]]\nname="std.order"\nsurface=["order.vive"]\n')
            shutil.copyfile(ROOT / 'surface/std/order.vive', lib / 'order.vive')
            self.invoke(root, 'pack', lib, '--no-summaries', '-o', root / 'order.vpkg')
            shutil.rmtree(lib)
            (root / 'vive.toml').write_text('[package]\nname="users"\nversion="1"\n'
                '[dependencies]\norders={artifact="order.vpkg"}\n'
                '[[module]]\nname="order_client"\nsurface=["client.vive"]\n')
            shutil.copyfile(ROOT / 'surface/tests/stdlib/order/client.vive', root / 'client.vive')
            for entry, a, b, expected in [('run_signed', 2, 3, 1), ('run_wide', 2**64-1, 1, 2**64-1)]:
                actual = self.invoke(root, 'run', root, '--entry', 'order_client.' + entry,
                                     '--inputs', str(a), str(b))
                self.assertEqual(json.loads(actual.stdout), {'status': 'ok', 'result': expected})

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
            for name in ('free-helper', 'with-effect'):
                with self.subTest(name=name):
                    path.write_bytes((PACKET / 'controls' / (name + '.vive')).read_bytes())
                    self.invoke(root, 'check', path.parent, expected=1)


if __name__ == '__main__':
    unittest.main()
