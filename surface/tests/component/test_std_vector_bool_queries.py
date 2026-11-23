"""Boolean vector queries preserve absence, refusal, and prior query contracts."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous
from surface.tests.component import test_std_vector_resident_find as resident_find

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/stdlib/vector-bool-queries'
OLD = ROOT/'surface/tests/stdlib/vector-find'
LIBRARY = ROOT/'surface/std/vector.vive'
CORE = ROOT/'core/std/vector_transfer.vive'


class StandardVectorBooleanQueries(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-vector-bool-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET/treatment/'std', root/'std')
            shutil.copy2(PACKET/treatment/'application.vive', root/'application.vive')
            yield root

    def test_frozen_boolean_contracts_and_prior_selected_APIs(self):
        # Preserve the old query vendor as a genuine selected-contract control.
        # Production may use a newer private find implementation.
        frozen = load(PACKET/'candidate/std/vector.vive', self.library)
        copied = load(PACKET/'control/std/vector.vive', self.library)
        production = load(LIBRARY, self.library)
        # The facade grows additively (swap/clear/truncate/dedup/resize land
        # after this packet froze); their shapes are pinned in the
        # vector-edits slice and the dedup/resize additions.
        self.assertEqual(set(production.api()['functions']),
                         set(copied.api()['functions'])
                         | {'contains', 'is_empty', 'swap', 'clear', 'truncate',
                            'dedup', 'resize'})
        for name in copied.api()['functions']:
            with self.subTest(prior=name):
                self.assertEqual(production.api(name), copied.api(name))
        for name, parameters in [
            ('contains', [['vec', 'std.vector.Vector'], ['key', 'std.vector.Value']]),
            ('is_empty', [['vec', 'std.vector.Vector']]),
        ]:
            with self.subTest(query=name):
                self.assertEqual(production.api(name), frozen.api(name))
                fn = production.api(name)['functions'][name]
                self.assertEqual(fn['parameters'], parameters)
                self.assertEqual(fn['access'], {'vec': 'view'})
                self.assertEqual(fn['result'], {'Result': ['Bool', 'std.vector.Refused']})
                self.assertTrue(fn['surface_only'])
                with self.assertRaises(Diagnostic) as caught:
                    export(production, name)
                self.assertEqual(caught.exception.code, 'S_ENTRY')
        self.assertEqual(production.observation['providers']['get'],
                         copied.observation['providers']['get'])
        self.assertEqual(production.observation['providers']['get']['ownerViews'], [0])
        self.assertNotIn('contains', production.observation['providers'])
        self.assertNotIn('is_empty', production.observation['providers'])

    def test_original_eight_histories_and_boolean_crosschecks_emit_both_Core_modes(self):
        current = json.loads((PACKET/'CASES.json').read_text())
        prior = json.loads((OLD/'CASES.json').read_text())
        self.assertEqual(current['cases'], prior['cases'])
        self.assertEqual(len(current['cases']), 8)
        self.assertEqual((PACKET/'control/application.vive').read_bytes(),
                         (OLD/'application.vive').read_bytes())
        expected = None
        for treatment in ('control', 'candidate'):
            with self.tree(treatment) as root:
                checked = load(root/'application.vive', self.library)
                if expected is None:
                    expected = checked.api('run')
                else:
                    self.assertEqual(checked.api('run'), expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    target = self.directory/(treatment+'-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_boolean_queries_compose_with_two_owned_vectors_and_later_get(self):
        # Keep production while placement compatible with the existing pair
        # append client. No count form or owner-limit change is introduced.
        anchor = '          result:=v.get(vec,1);'
        inserted = '''          match v.contains(vec,second) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(present) => { if !present { b:=v.release(donor); a:=v.release(vec); return Err(0); } }
          }
          match v.is_empty(donor) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(empty) => { if !empty { b:=v.release(donor); a:=v.release(vec); return Err(0); } }
          }
'''
        self.assertEqual(resident_find.APPEND_CLIENT.count(anchor), 1)
        source = resident_find.APPEND_CLIENT.replace(anchor, inserted+anchor)
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/vector.vive')
            checked = load(root/'append.vive', self.library, source=source)
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                self.assertIn('call vector_append<word> ', core)
                target = self.directory/('bool-append-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_actual_Core_refusal_remains_distinct_from_false_and_empty(self):
        supplemental = json.loads((PACKET/'refusal/CASES.json').read_text())
        self.assertEqual(supplemental['schema'], 'std-vector-bool-controlled-refusal-1')
        self.assertEqual(supplemental['calls'], ['inline', 'shared'])
        self.assertEqual(len(supplemental['rows']), 4)
        self.assertEqual((supplemental['new_controlled_scenarios'],
                          supplemental['new_reference_observations'],
                          supplemental['native_refusal_observations']), (4, 8, 0))
        # Both projections come from actual checked Core; only the len binding
        # changes for the fail-only producer. Production is never modified.
        providers = {'normal': self.library,
                     'refused': self.provider(PACKET/supplemental['refusal_provider'],
                                              self.directory)}
        candidate = (PACKET/supplemental['vendor']).read_text()
        source = (PACKET/supplemental['source']).read_text()
        edit = supplemental['vendor_edit']
        self.assertEqual(candidate.count(edit['old']), edit['count'])
        observed = 0
        for row in supplemental['rows']:
            with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
                root = Path(temporary)
                (root/'std').mkdir()
                vendor = candidate
                if row['provider'] == 'refused':
                    vendor = vendor.replace(edit['old'], edit['new'])
                (root/'std/vector.vive').write_text(vendor)
                checked = load(root/'application.vive', providers[row['provider']], source=source)
                for mode in supplemental['calls']:
                    with self.subTest(scenario=row['id'], mode=mode):
                        core, mapping = export(checked, row['entry'], calls=mode)
                        self.assertTrue(mapping)
                        target = self.directory/('bool-refusal-'+row['id']+'-'+mode+'.vive')
                        target.write_text(core)
                        self.core_admits(target)
                        case = ','.join(map(str, row['inputs']))+'/-1'
                        result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                            'env', 'lean', '--run', ROOT/supplemental['reference'], target, case],
                            capture_output=True, text=True, timeout=120)
                        self.assertEqual(result.returncode, 0,
                                         f'actual Reference exit {result.returncode}\n{result.stdout}{result.stderr}')
                        lines = result.stdout.splitlines()
                        self.assertEqual(len(lines), 1, result.stdout+result.stderr)
                        self.assertEqual(json.loads(lines[0]), row['reference_expected'])
                        observed += 1
        self.assertEqual(observed, 8)
