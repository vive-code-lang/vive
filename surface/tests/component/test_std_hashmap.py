"""Word-key property checks preserve real provider requirements and map exits."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/stdlib/hashmap'
LIBRARY = ROOT/'surface/std/hashmap.vive'
CORE = ROOT/'core/std/owned_hash_map.vive'


class StandardHashmap(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-hashmap-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def test_direct_and_wire_Core_properties_discharge_without_erasing_other_authority(self):
        snapshot = self.directory/'actual-interface.json'
        snapshot.write_text(json.dumps(self.library.interface))
        result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
            'env', 'lean', '--run', PACKET/'WordPropertyTransport.lean', CORE, snapshot],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0,
                         f'actual property fixture exit {result.returncode}\n{result.stdout}{result.stderr}')
        self.assertIn('PASS direct and wire word property checks; residual authority and explanations remain fenced', result.stdout)

    def test_prior_public_operations_and_scalar_snapshots_keep_Core_contracts(self):
        frozen = load(PACKET/'std/hashmap.vive', self.library)
        module = load(LIBRARY, self.library)
        api = module.api()
        prior = {'init', 'len', 'capacity', 'release', 'insert'}
        self.assertEqual(set(api['functions']), prior | {'get'})
        for name in prior:
            self.assertEqual(module.api(name), frozen.api(name))
        self.assertEqual(api['resources'], ['std.hashmap.Map'])
        self.assertEqual(api['domains']['std.hashmap.Inserted'], [0,1])
        for name in ('Count', 'Key', 'Value'):
            self.assertEqual(api['domains']['std.hashmap.'+name], [0,'18446744073709551615'])
        insert = api['functions']['insert']
        self.assertEqual(insert['parameters'], [['map','std.hashmap.Map'],
                         ['key','std.hashmap.Key'], ['value','std.hashmap.Value']])
        self.assertEqual(insert['access'], {'map':'edit'})
        self.assertEqual(insert['result'], {'Result':['std.hashmap.Inserted','std.hashmap.Refused']})
        self.assertTrue(insert['surface_only'])
        plan = module.observation['providers']['insert']
        self.assertEqual(plan['callee'], 'map_insert<word,word>')
        self.assertEqual(plan['inputs'], [0,1,2])
        self.assertEqual(plan['ok'], {'outputs':[3],'singleton':None})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner, key, value, inserted = plan['formals']
        self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
        for formal in (key,value):
            self.assertTrue(formal['entry'] and formal['err'])
            self.assertFalse(formal['ok'])
        self.assertFalse(inserted['entry'] or inserted['err'])
        self.assertTrue(inserted['ok'])
        with self.assertRaises(Diagnostic) as caught:
            export(module, 'insert')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            shutil.copytree(PACKET/'std', root/'std')
            shutil.copy2(PACKET/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                self.assertIn('call map_insert<word,word> ', core)
                target = self.directory/('map-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)

    def test_malformed_requirement_rows_refuse_when_their_real_procedure_is_selected(self):
        good = load(PACKET/'application.vive', self.library)
        self.assertEqual(good.api('run')['functions']['run']['result'], 'hashmap_subset_client.Report')
        malformed = [
            ({'kind':'unknownAuthority','type':{'kind':'parameter','name':'K'}},
             'unsupported checked Core requirement kind'),
            ({'kind':'key','type':{'kind':'parameter','name':'K'},'unchecked':True},
             'unsupported checked Core requirement field'),
            ({'kind':'key','type':{'kind':'parameter','name':'K','unchecked':True}},
             'malformed checked Core requirement type'),
            ({'kind':'key','type':{'kind':'parameter','name':'K'},
              'ifFault':{'procedure':'map_insert','types':[]}},
             'unsupported checked Core requirement field'),
        ]
        for row, message in malformed:
            with self.subTest(row=row):
                interface = deepcopy(self.library.interface)
                insert = next(p for p in interface['procedures'] if p['name']=='map_insert')
                insert['requirements'] = [row]
                broken = Provider.for_source(CORE, interface, output_directory=self.directory)
                # Loading the catalog is lazy per procedure; selecting insert
                # through the actual Source prototype must report its error.
                with self.assertRaises(Diagnostic) as caught:
                    load(PACKET/'application.vive', broken)
                self.assertEqual(caught.exception.code, 'S_LIBRARY')
                self.assertIn(message, caught.exception.message)
