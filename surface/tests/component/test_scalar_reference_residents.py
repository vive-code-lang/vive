"""One copied numeric reference closes before either resident Source arm."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/scalar-reference-residents'
OLD = ROOT/'surface/tests/stdlib/hashmap'
CORE = ROOT/'core/std/owned_hash_map.vive'
LIBRARY = ROOT/'surface/std/hashmap.vive'


class ScalarReferenceResidents(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-scalar-ref-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    @contextmanager
    def tree(self, treatment='candidate'):
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET/treatment/'std', root/'std')
            shutil.copy2(PACKET/treatment/'application.vive', root/'application.vive')
            yield root

    def emit_Core(self, checked, label):
        for mode in ('inline','shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            target = self.directory/(label+'-'+mode+'.vive')
            target.write_text(core)
            self.core_admits(target)

    def test_genuine_plan_get_API_scalar_snapshots_and_reordered_actuals_admit_Core(self):
        frozen = load(PACKET/'candidate/std/hashmap.vive', self.library)
        original = load(PACKET/'control/std/hashmap.vive', self.library)
        production = load(LIBRARY, self.library)
        self.assertEqual(set(frozen.api()['functions']), set(original.api()['functions']) | {'get'})
        for name in frozen.api()['functions']:
            self.assertEqual(production.api(name), frozen.api(name))
        self.assertEqual(production.observation['providers']['map_word'],
                         frozen.observation['providers']['map_word'])
        for name in original.api()['functions']:
            self.assertEqual(production.api(name), original.api(name))
        fn = production.api('get')['functions']['get']
        self.assertEqual(fn['parameters'], [['map','std.hashmap.Map'], ['key','std.hashmap.Key']])
        self.assertEqual(fn['access'], {'map':'view'})
        self.assertEqual(fn['result'], {'Result':['std.hashmap.Value','std.hashmap.Empty']})
        self.assertTrue(fn['surface_only'])
        self.assertNotIn('map_word', production.api()['functions'])
        self.assertNotIn('std.hashmap.MapWord', production.api()['resources'])
        with self.assertRaises(Diagnostic) as caught:
            export(production, 'get')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        plan = production.observation['providers']['map_word']
        self.assertEqual(plan['callee'], 'map_get<word,word>')
        self.assertEqual(plan['inputs'], [0,1])
        self.assertEqual(plan['ownerViews'], [0])
        self.assertEqual(plan['wordViews'], [1])
        self.assertEqual(plan['resident'], {'role':'std.hashmap.MapWord','parentInput':0,'reference':0,'output':2})
        parent, query, output = plan['formals']
        self.assertEqual(query['ty'], {'kind':'ref','element':{'kind':'word'}})
        self.assertTrue(query['entry'] and query['ok'] and query['err'])
        for formal in (parent,query):
            self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
            self.assertIsNone(formal['loanFrom'])
            self.assertIsNone(formal['loanFromAny'])
            self.assertIsNone(formal['pairedFrom'])
        self.assertFalse(output['entry'])
        self.assertTrue(output['ok'])
        self.assertFalse(output['err'])
        self.assertEqual(output['loanFrom'], parent['name'])
        self.assertIsNone(output['loanFromAny'])
        self.assertIsNone(output['pairedFrom'])
        for prior in original.observation['providers'].values():
            self.assertNotIn('wordViews', prior)
        for name, prior in original.observation['providers'].items():
            self.assertEqual(production.observation['providers'][name], prior)
        self.assertNotIn('std.hashmap.MapWord', production.observation['owner_types'])
        expected = None
        for treatment in ('control','candidate'):
            with self.tree(treatment) as root:
                checked = load(root/'application.vive', self.library)
                if expected is None: expected = checked.api('run')
                else: self.assertEqual(checked.api('run'), expected)
                self.emit_Core(checked, treatment)
        with self.tree() as root:
            vendor = root/'std/hashmap.vive'
            source = vendor.read_text()
            declaration = 'map_word(view map:Map,query:Key)'
            call = 'match map_word(map,key)'
            self.assertEqual(source.count(declaration), 1)
            self.assertEqual(source.count(call), 1)
            source = source.replace(declaration, 'map_word(query:Key,view renamed:Map)').replace(call, 'match map_word(key,map)')
            vendor.write_text(source)
            checked = load(root/'application.vive', self.library)
            reordered = checked.observation['providers']['std.hashmap.map_word']
            self.assertEqual(reordered['inputs'], [1,0])
            self.assertEqual(reordered['wordViews'], [1])
            self.assertEqual(reordered['ownerViews'], [0])
            self.assertEqual(reordered['resident']['parentInput'], 1)
            self.emit_Core(checked, 'reordered')

    def test_numeric_modes_one_reference_and_parent_only_output_origins_stay_checked(self):
        with self.tree() as root:
            vendor = root/'std/hashmap.vive'
            source = vendor.read_text()
            load(root/'application.vive', self.library)
            for label, edited in [
                ('Bool', source.replace('query:Key)', 'query:Bool)', 1).replace('map_word(map,key)', 'map_word(map,key==0)', 1)),
                ('edit', source.replace('query:Key)', 'edit query:Key)', 1)),
                ('hole', source.replace('query:Key)', 'query)', 1)),
                ('name', source.replace('query:Key)', 'wrong:Key)', 1)),
            ]:
                with self.subTest(source=label):
                    vendor.write_text(edited)
                    with self.assertRaises(Diagnostic) as caught:
                        load(root/'application.vive', self.library)
                    # These two prototypes fail the earlier operation-role gate.
                    expected = 'S_OPERATION' if label in ('edit','hole') else 'S_LIBRARY'
                    self.assertEqual(caught.exception.code, expected)
            vendor.write_text(source)
            mutations = ['query-loan','any-loan','paired-loan','two-refs','wrong-pointee','not-retained']
            for label in mutations:
                with self.subTest(frame=label):
                    interface = deepcopy(self.library.interface)
                    procedure = next(p for p in interface['procedures'] if p['name']=='map_get')
                    query = next(f for f in procedure['formals'] if f['name']=='query')
                    result = next(f for f in procedure['formals'] if f['name']=='value')
                    if label == 'query-loan': result['loanFrom'] = 'query'
                    elif label == 'any-loan': result['loanFromAny'] = ['map','query']
                    elif label == 'paired-loan': result['pairedFrom'] = ['map','query']
                    elif label == 'two-refs':
                        extra = deepcopy(query); extra['name'] = 'second_query'
                        procedure['formals'].insert(2, extra)
                    elif label == 'wrong-pointee': query['ty'] = {'kind':'ref','element':{'kind':'buffer','element':{'kind':'word'}}}
                    elif label == 'not-retained': query['err'] = False
                    broken = Provider.for_source(CORE, interface, output_directory=self.directory)
                    with self.assertRaises(Diagnostic) as caught:
                        load(root/'application.vive', broken)
                    self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_actual_Core_key_home_lifetime_control_and_exact_case_reuse(self):
        self.core_admits(PACKET/'Core-control-fixed.vive')
        result = subprocess.run([ROOT/'core/.lake/build/bin/vive','check', PACKET/'Core-early-key-home-fixed.vive'],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 1, result.stdout+result.stderr)
        self.assertIn("'key_home' has a live read span or reference", result.stderr)
        self.assertIn("Finish using 'query'", result.stderr)
        cases = json.loads((PACKET/'CASES.json').read_text())
        old = json.loads((OLD/'CASES.json').read_text())
        self.assertEqual(cases['cases'], old['cases'])
        self.assertEqual(len(cases['cases']), 5)
