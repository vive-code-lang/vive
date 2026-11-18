"""Numeric predicate result identity stays separate from its numeric request."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/inference/numeric-predicates'


class NumericPredicates(unittest.TestCase):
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
        load(PACKET / 'controls/match-anchor-corrected.vive')
        self.assertEqual(load(PACKET / 'controls/unused-public-predicate.vive').functions, {})

    def test_ambiguous_or_incompatible_contracts_are_not_grounded_by_Bool(self):
        for name in ('ambiguous-literals', 'zero-numeric-inputs', 'only-bool-auxiliary',
                'numeric-result-context', 'bool-for-numeric', 'equal-range-nominals',
                'bool-body-type-error', 'fixed-domain-result', 'unused-private-predicate'):
            with self.subTest(name=name), self.assertRaises(Diagnostic) as caught:
                load(PACKET / 'controls' / (name + '.vive'))
            self.assertNotEqual(caught.exception.code, 'S_SYNTAX')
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
