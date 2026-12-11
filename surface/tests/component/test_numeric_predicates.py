"""Numeric predicate result identity stays separate from its numeric request."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, check, load
from surface.tools import context
from surface.tools.native_frontend import request

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/inference/numeric-predicates'


class NumericPredicates(unittest.TestCase):
    def test_intrinsic_spelling_keeps_the_numeric_binder_distinct(self):
        source = '''module widths;
            pub less[Bool](x y:Bool, enabled:bool) -> bool { return enabled && x < y; }
            pub run(a b:u8) -> bool { return less(i16(a) - i16(b), 0, true); }
        '''
        program = check(source)
        self.assertEqual(program.api('less')['schemes']['less']['result'], 'bool')
        free = source.replace('Bool', 'T')
        self.assertEqual(check(free).api('less'), check(free.replace('bool', 'Bool')).api('less'))
        for inputs, expected in [([1,255], {'status': 'ok', 'value': True}),
                                 ([255,1], {'status': 'ok', 'value': False}),
                                 ([1,256], {'status': 'trap'})]:
            self.assertEqual(request('run', **program.fields, entry='run', inputs=inputs)['observation'], expected)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/'vive.toml').write_text('[package]\nname="test"\nversion="1"\n'
                '[[module]]\nname="widths"\nsurface=["widths.vive"]\n')
            for scheme in (source, source.replace('pub less', 'less')):
                (root/'widths.vive').write_text(scheme)
                self.assertEqual(self.invoke(root, 'run', root, '--entry', 'widths.run',
                    '--inputs', '1', '255')['result'], 1)
            (root/'widths.vive').write_text(source + 'pub domain bool = 0..3;')
            self.assertIn('nominal type bool', self.invoke(root, 'check', root, expected=1))
            (root/'widths.vive').write_text('''module widths;
                domain u8 = 0..3;
                pub small[T](x:T)->bool { return u8(x) < 3; }
            ''')
            self.assertIn('nominal type u8', self.invoke(root, 'check', root, expected=1))

    def test_authored_domain_and_inferred_helper_shadow_intrinsics(self):
        program = check('''module shadow;
            pub domain Word = 0..7;
            u8(x) -> Word { return x + 1; }
            pub run(x:word) -> Word { return u8(Word(x)); }
        ''')
        self.assertEqual(program.api('run')['domains'], {'Word': [0,7], 'word': [0,str(2**64-1)]})
        self.assertEqual(request('run', **program.fields, entry='run', inputs=[6])['observation']['value'], 7)
        self.assertEqual(request('run', **program.fields, entry='run', inputs=[8])['observation']['status'], 'trap')

    def test_helper_cannot_capture_an_imported_or_specialized_conversion(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root/'conv.vive').write_text('module conv; pub narrow(x:u16)->u8 { return u8(x); }')
            (root/'app.vive').write_text('''module app;
                import conv as c;
                u8(x:u16)->u8 { return 5; }
                id[T](x:T)->T { return T(x); }
                pub run(x:u16)->u8 { y:u8 := c.narrow(x); return id(y) + u8(x); }
            ''')
            program = load(root/'app.vive')
            self.assertEqual(request('run', **program.fields, entry='run', inputs=[7])['observation']['value'], 12)
            self.assertEqual(request('run', **program.fields, entry='run', inputs=[256])['observation']['status'], 'trap')
            (root/'vive.toml').write_text('[package]\nname="test"\nversion="1"\n'
                '[[module]]\nname="app"\nsurface=["app.vive"]\n'
                '[[module]]\nname="conv"\nsurface=["conv.vive"]\n')
            self.assertEqual(self.invoke(root, 'run', root, '--entry', 'app.run', '--inputs', '7')['result'], 12)

    def invoke(self, root, action, package, *extra, expected=0):
        result = subprocess.run([ROOT / 'vive', 'package', action, package,
            '--cache', root / 'cache', '--cc', '/usr/bin/cc', *extra],
            env=dict(os.environ, VIVE_PACKAGE_CORE=str(ROOT / 'core/.lake/build/bin/packageCore')),
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return json.loads(result.stdout) if expected == 0 else result.stderr

    def test_source_results_and_private_discovery_keep_numeric_requests_separate(self):
        checked = load(PACKET / 'controls/source-schemes.vive')
        instances = [r for r in checked.functions.values() if 'template_instance' in r]
        self.assertEqual(len(instances), 4)
        self.assertTrue(all(r['result'] == 'Bool' for r in instances))
        self.assertEqual({r['template_instance']['argument'] for r in instances},
            {'Count', 'Byte', 'Secret'})
        relay = checked.functions['relay']
        self.assertEqual(relay['parameters'], [['a', 'Byte'], ['b', 'Byte']])
        self.assertEqual(relay['result'], 'Bool')
        details = context.describe(checked, 'run_less', dependencies=True)
        self.assertEqual(details['templates']['less']['result'], 'Bool')
        self.assertEqual(details['templates']['less']['type_parameters'], ['T'])
        explicit = load(PACKET / 'controls/explicit.vive')
        self.assertEqual(checked.api()['functions'], explicit.api()['functions'])
        self.assertEqual(checked.api()['domains'], explicit.api()['domains'])
        load(PACKET / 'controls/private-schemes.vive')
        anchor = PACKET / 'controls/match-anchor-corrected.vive'
        load(anchor)
        with self.assertRaises(Diagnostic) as caught:
            load(anchor, source=anchor.read_text().replace('same(value,limit)', 'same(true,limit)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')
        self.assertEqual(load(PACKET / 'controls/unused-public-predicate.vive').functions, {})

    def test_ambiguous_or_incompatible_contracts_are_not_grounded_by_Bool(self):
        for name in ('ambiguous-literals', 'zero-numeric-inputs', 'only-bool-auxiliary',
                'numeric-result-context', 'bool-for-numeric', 'equal-range-nominals',
                'bool-body-type-error', 'fixed-domain-result', 'unused-private-predicate'):
            with self.subTest(name=name), self.assertRaises(Diagnostic) as caught:
                load(PACKET / 'controls' / (name + '.vive'))
            if name in ('ambiguous-literals', 'zero-numeric-inputs',
                    'only-bool-auxiliary', 'unused-private-predicate'):
                self.assertEqual(caught.exception.code, 'S_INFERENCE')
            elif name in ('numeric-result-context', 'bool-for-numeric',
                    'equal-range-nominals', 'bool-body-type-error'):
                self.assertEqual(caught.exception.code, 'S_TYPE')
            else:
                self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        for name in ('lexical-bool-existing', 'lexical-bool-zero-existing'):
            checked = load(PACKET / 'controls' / (name + '.vive'))
            instances = [r for r in checked.functions.values() if 'template_instance' in r]
            self.assertEqual(len(instances), 1)
            self.assertEqual(instances[0]['result'], 'Count')

    def test_declared_Bool_and_previous_result_exclusion_are_explicit(self):
        from benchmarks.build import lake_for
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', PACKET / 'controls/DeclaredBoolCorrected.lean'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('numeric predicate fixed/lexical result controls: passed', result.stdout)
        old = ROOT / 'surface/tests/inference/package-bool-auxiliaries'
        load(old / 'controls/result-widening.vive')
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(old / 'library', root / 'library')
            (root / 'library/source.vive').write_bytes(
                (old / 'controls/result-widening.vive').read_bytes())
            self.invoke(root, 'check', root / 'library')

    def test_direct_logical_Bool_result_uses_existing_word_transport(self):
        direct = json.loads((PACKET / 'DIRECT_BOOL.json').read_text())
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET / 'library', root / 'library')
            client = root / 'client'
            client.mkdir()
            (client / 'source.vive').write_text(direct['client'])
            (client / 'vive.toml').write_text(direct['manifest'])
            self.invoke(root, 'pack', root / 'library', '--no-summaries',
                '-o', root / 'predicate-library.vpkg')
            shutil.rmtree(root / 'library')
            for row in json.loads((PACKET / 'EXPECTED.json').read_text())['contexts']:
                if row['id'] not in direct['cases_from_EXPECTED']:
                    continue
                actual = self.invoke(root, 'run', client, '--entry', 'client.run',
                    '--inputs', *map(str, row['inputs']))
                self.assertEqual(actual, {'status': 'ok' if row['outer'] else 'err',
                    'result': row['words'][0] if row['outer'] else None})

    def test_source_absent_predicate_definitions_and_exact_signature(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in ('library', 'client_count', 'client_byte'):
                shutil.copytree(PACKET / name, root / name)
            archive = root / 'predicate-library.vpkg'
            self.invoke(root, 'pack', root / 'library', '--no-summaries', '-o', archive)
            shutil.rmtree(root / 'library')
            signatures = self.invoke(root, 'signature', archive)['signatures']
            self.assertEqual({r['name'] for r in signatures},
                {'predicates.same', 'predicates.less', 'predicates.within'})
            self.assertTrue(all(r['success'] == [{'name': 'result', 'type': 'Bool'}]
                and r['type_params'] == ['T'] for r in signatures))
            for row in json.loads((PACKET / 'EXPECTED.json').read_text())['contexts']:
                with self.subTest(case=row['id']):
                    actual = self.invoke(root, 'run', root / row['package'], '--entry',
                        row['entry'], '--inputs', *map(str, row['inputs']))
                    self.assertEqual(actual, {'status': 'ok' if row['outer'] else 'err',
                        'result': row['words'][0] if row['outer'] else None})


if __name__ == '__main__':
    unittest.main()
