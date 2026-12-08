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
REMOVAL = ROOT/'surface/tests/stdlib/hashmap-remove'
UPSERT = ROOT/'surface/tests/stdlib/hashmap-upsert'
ENTRIES = ROOT/'surface/tests/stdlib/hashmap-remove-entry'
MEMBERSHIP = ROOT/'surface/tests/stdlib/hashmap-membership'
CAPACITY = ROOT/'surface/tests/stdlib/hashmap-capacity'
CLEARING = ROOT/'surface/tests/stdlib/hashmap-clearing'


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
        self.assertEqual(set(api['functions']), prior | {'get', 'remove', 'upsert', 'contains', 'is_empty', 'reserve', 'shrink_to', 'shrink_to_fit', 'clear', 'remove_entry', 'take_entry',
                                                         'drain', 'drain_len', 'drain_finish_empty', 'release_drain', 'into_iter', 'into_len', 'release_into'})
        for name in prior:
            self.assertEqual(module.api(name), frozen.api(name))
        # get, remove and upsert keep their individually pinned API shapes in
        # their own tests; the frozen candidate packet predates them.
        self.assertEqual(api['resources'], ['std.hashmap.Drain', 'std.hashmap.Map', 'std.hashmap.MapInto'])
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

    def test_remove_retains_map_and_key_and_preserves_probe_chain(self):
        module = load(LIBRARY, self.library)
        remove = module.api('remove')['functions']['remove']
        self.assertEqual(remove['parameters'], [['map','std.hashmap.Map'], ['key','std.hashmap.Key']])
        self.assertEqual(remove['access'], {'map':'edit'})
        self.assertEqual(remove['result'], {'Result':['std.hashmap.Value','std.hashmap.Empty']})
        plan = module.observation['providers']['remove']
        self.assertEqual(plan['callee'], 'map_remove<word,word>')
        self.assertEqual(plan['inputs'], [0,1])
        self.assertEqual(plan['ok'], {'outputs':[2],'singleton':None})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner, key, _ = plan['formals']
        self.assertTrue(all(f['entry'] and f['ok'] and f['err'] for f in (owner,key)))
        cases = json.loads((REMOVAL/'CASES.json').read_text())
        # The recorded keys no longer collide. These four start at bucket 7
        # of 8 under Fibonacci placement, so removal must shift across zero.
        cases.append({'inputs': [8, 21, 55, 144], 'deny_allocation': -1, 'words': [0, 10, 0, 2]})
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':1,
                     'elements_held':0, 'fault':None} for case in cases]
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(REMOVAL/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_remove<word,word> ', core)
                    target = self.directory/('remove-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)

    def test_upsert_replaces_in_place_and_keeps_insert_only_duplicates(self):
        module = load(LIBRARY, self.library)
        upsert = module.api('upsert')['functions']['upsert']
        self.assertEqual(upsert['parameters'], [['map','std.hashmap.Map'], ['key','std.hashmap.Key'], ['value','std.hashmap.Value']])
        self.assertEqual(upsert['access'], {'map':'edit'})
        self.assertEqual(upsert['result'], {'Result':['std.hashmap.Done','std.hashmap.Refused']})
        plan = module.observation['providers']['upsert']
        self.assertTrue(upsert['surface_only'])
        self.assertEqual(plan['callee'], 'map_put<word,word>')
        self.assertEqual(plan['inputs'], [0,1,2])
        self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner, key, value = plan['formals']
        self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
        self.assertTrue(all(f['entry'] and f['err'] and not f['ok'] for f in (key,value)))
        with self.assertRaises(Diagnostic) as caught:
            export(module, 'upsert')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((UPSERT/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                     'elements_held':0, 'fault':None}
                    for case, attempt in zip(cases, (1,1,1,1,2,1))]
        def interpreter_stack():
            # The interpreted Core checker (prepareBindings/checkBindings under
            # lean --run) recurses with procedure length: the inline export of
            # this client overflows the default 8 MiB stack during
            # Vive.Compiler.load; 16 MiB suffices and the compiled vive check
            # admits the same file at 8 MiB. The Lean reference only, not the
            # native path. Preserve the inherited hard limit.
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(UPSERT/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_put<word,word> ', core)
                    target = self.directory/('upsert-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)

    def test_membership_queries_separate_hits_from_misses(self):
        module = load(LIBRARY, self.library)
        contains = module.api('contains')['functions']['contains']
        self.assertEqual(contains['parameters'], [['map','std.hashmap.Map'], ['key','std.hashmap.Key']])
        self.assertEqual(contains['access'], {'map':'edit'})
        self.assertEqual(contains['result'], {'Result':['Bool','std.hashmap.Refused']})
        self.assertTrue(contains['surface_only'])
        plan = module.observation['providers']['contains']
        self.assertEqual(plan.get('ownerViews', []), [])
        self.assertEqual(plan['callee'], 'map_contains<word,word>')
        self.assertEqual(plan['inputs'], [0,1])
        self.assertEqual(plan['ok'], {'outputs':[2],'singleton':None})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner, key, found = plan['formals']
        self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
        self.assertTrue(key['entry'] and key['ok'] and key['err'])
        self.assertFalse(found['entry'] or found['err'])
        self.assertTrue(found['ok'])
        with self.assertRaises(Diagnostic) as caught:
            export(module, 'contains')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        empty = module.api('is_empty')['functions']['is_empty']
        self.assertEqual(empty['parameters'], [['map','std.hashmap.Map']])
        self.assertEqual(empty['access'], {'map':'view'})
        self.assertEqual(empty['result'], {'Result':['Bool','std.hashmap.Refused']})
        self.assertTrue(empty['surface_only'])
        plan = module.observation['providers']['is_empty']
        self.assertEqual(plan['ownerViews'], [0])
        self.assertEqual(plan['callee'], 'map_is_empty<word,word>')
        self.assertEqual(plan['inputs'], [0])
        self.assertEqual(plan['ok'], {'outputs':[1],'singleton':None})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner, vacant = plan['formals']
        self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
        self.assertFalse(vacant['entry'] or vacant['err'])
        self.assertTrue(vacant['ok'])
        with self.assertRaises(Diagnostic) as caught:
            export(module, 'is_empty')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        historical = json.loads((MEMBERSHIP/'CASES.json').read_text())
        fibonacci = json.loads((MEMBERSHIP/'FIBONACCI-CASES.json').read_text())
        cases = historical + fibonacci
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                     'elements_held':0, 'fault':None}
                    for case, attempt in zip(cases, (1,1,1,1,1,2) + (1,)*len(fibonacci), strict=True)]
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(MEMBERSHIP/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_contains<word,word> ', core)
                    self.assertIn('call map_is_empty<word,word> ', core)
                    target = self.directory/('membership-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)


    def test_capacity_verbs_retain_contents_across_rehash_and_refusal(self):
        module = load(LIBRARY, self.library)
        expected_shapes = {
            'reserve': (['map','additional'], 'map_reserve<word,word>'),
            'shrink_to': (['map','minimum'], 'map_shrink_to<word,word>'),
            'shrink_to_fit': (['map'], 'map_shrink_to_fit<word,word>'),
        }
        expected_parameters = {
            'reserve': [['map','std.hashmap.Map'], ['additional','std.hashmap.Count']],
            'shrink_to': [['map','std.hashmap.Map'], ['minimum','std.hashmap.Count']],
            'shrink_to_fit': [['map','std.hashmap.Map']],
        }
        for name, (parameter_names, callee) in expected_shapes.items():
            fn = module.api(name)['functions'][name]
            self.assertEqual(fn['parameters'], expected_parameters[name])
            self.assertEqual(fn['access'], {'map':'edit'})
            self.assertEqual(fn['result'], {'Result':['std.hashmap.Done','std.hashmap.Refused']})
            self.assertTrue(fn['surface_only'])
            plan = module.observation['providers'][name]
            self.assertEqual(plan['callee'], callee)
            self.assertEqual(plan['inputs'], [0,1] if len(parameter_names)==2 else [0])
            self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
            self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
            owner = plan['formals'][0]
            self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
            # The Core verbs declare ordinary retained scalars: live on entry,
            # ok and err. shrink_to_fit takes no scalar.
            for scalar in plan['formals'][1:]:
                self.assertTrue(scalar['entry'] and scalar['ok'] and scalar['err'])
            with self.assertRaises(Diagnostic) as caught:
                export(module, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((CAPACITY/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                     'elements_held':0, 'fault':None}
                    for case, attempt in zip(cases, (2,1,3,3,1,1))]
        def interpreter_stack():
            # Same interpreted-checker recursion headroom as the membership
            # client; preserve the inherited hard limit.
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(CAPACITY/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_reserve<word,word> ', core)
                    self.assertIn('call map_shrink_to<word,word> ', core)
                    self.assertIn('call map_shrink_to_fit<word,word> ', core)
                    target = self.directory/('capacity-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)


    def test_clear_drains_contents_and_keeps_the_backing_reusable(self):
        module = load(LIBRARY, self.library)
        clear = module.api('clear')['functions']['clear']
        self.assertEqual(clear['parameters'], [['map','std.hashmap.Map']])
        self.assertEqual(clear['access'], {'map':'edit'})
        self.assertEqual(clear['result'], {'Result':['std.hashmap.Done','std.hashmap.Refused']})
        self.assertTrue(clear['surface_only'])
        plan = module.observation['providers']['clear']
        self.assertEqual(plan['callee'], 'map_clear<word,word>')
        self.assertEqual(plan['inputs'], [0])
        self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
        self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
        owner = plan['formals'][0]
        self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
        with self.assertRaises(Diagnostic) as caught:
            export(module, 'clear')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((CLEARING/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                     'elements_held':0, 'fault':None}
                    for case, attempt in zip(cases, (1,2,1,1,1))]
        def interpreter_stack():
            # Same interpreted-checker recursion headroom as the sibling
            # clients; preserve the inherited hard limit.
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(CLEARING/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_clear<word,word> ', core)
                    target = self.directory/('clearing-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)


    def test_entry_procedures_return_the_stored_pair_through_both_adapters(self):
        module = load(LIBRARY, self.library)
        expected = {
            'remove_entry': ('map_remove_entry<word,word>', [0,1], [['map','std.hashmap.Map'], ['query','std.hashmap.Key']], True),
            'take_entry': ('map_take_entry<word,word>', [0,1], [['map','std.hashmap.Map'], ['key','std.hashmap.Key']], False),
        }
        for name, (callee, inputs, parameters, adapted) in expected.items():
            fn = module.api(name)['functions'][name]
            self.assertEqual(fn['parameters'], parameters)
            self.assertEqual(fn['access'], {'map':'edit'})
            self.assertEqual(fn['result'], 'std.hashmap.Removal')
            self.assertTrue(fn['surface_only'])
            plan = module.observation['providers'][name]
            self.assertEqual(plan['callee'], callee)
            self.assertEqual(plan['inputs'], inputs)
            if adapted:
                self.assertEqual(plan['wordViews'], [1])
            else:
                self.assertNotIn('wordViews', plan)
            self.assertEqual(plan['ok'], {'outputs':[2,3],'singleton':None})
            self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
            for formal in plan['formals']:
                if formal['entry']:
                    self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
                else:
                    self.assertFalse(formal['entry'] or formal['err'])
                    self.assertTrue(formal['ok'])
            with self.assertRaises(Diagnostic) as caught:
                export(module, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((ENTRIES/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        rows = [{'status':'returned', 'words':case['words'], 'allocation_attempts':1,
                 'elements_held':0, 'fault':None} for case in cases]
        def interpreter_stack():
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/hashmap.vive')
            shutil.copy2(ENTRIES/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call map_remove_entry<word,word> ', core)
                    self.assertIn('call map_take_entry<word,word> ', core)
                    self.assertIn('ref.local ', core)
                    target = self.directory/('entries-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], rows)


    def test_current_collision_cases_reach_a_wrapped_probe_chain(self):
        entries = {row['id']: row['inputs'] for row in json.loads((ENTRIES/'CASES.json').read_text())}
        home_remove = entries['fibonacci-wrap-home-remove']
        first, second, third = (home_remove[i] for i in (1, 3, 5))
        displaced = entries['fibonacci-wrap-displaced-remove']
        upserted = entries['fibonacci-wrap-upsert-in-place']
        membership, = json.loads((MEMBERSHIP/'FIBONACCI-CASES.json').read_text())
        self.assertEqual((displaced[1], displaced[3], displaced[5]), (first, second, third))
        self.assertEqual((upserted[1], upserted[3]), (first, second))
        self.assertEqual((membership['inputs'][4], membership['inputs'][1]), (first, second))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            fixture = Path(temporary)/'std'
            shutil.copytree(CORE.parent, fixture)
            probe = fixture/'owned_map_storage.vive'
            with probe.open('a') as source:
                source.write('\n' + (ENTRIES/'placement.vive').read_text())
            self.core_admits(probe)
            reference = ROOT/'surface/tests/collections/vector/Reference.lean'
            result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                'env', 'lean', '--run', reference, probe, f'{first},{second},{third}/-1', '12,17,27/-1'],
                capture_output=True, text=True, timeout=120)
            self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
            placed, historical = map(json.loads, result.stdout.splitlines())
            self.assertEqual(placed, {
                'status':'returned', 'words':[first,7,second,7,third,7],
                'allocation_attempts':1, 'elements_held':0, 'fault':None,
            })
            self.assertEqual((historical['status'], historical['words']), ('trap', []))

    def test_take_mode_owner_with_a_reference_scalar_is_refused(self):
        # The adapter profile requires an edit owner: a take-mode owner whose
        # Core callee carries a ref<word> query formal must not adapt.
        facade = LIBRARY.read_text() + """
pub sum TakeRemoval { Ok(Map,Value), Err(Map,Empty) }
pub take_ref(take map:Map,query:Key)->TakeRemoval = map_remove_ref[word,word];
"""
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            (root/'std/hashmap.vive').write_text(facade)
            with self.assertRaises(Diagnostic) as caught:
                load(root/'std/hashmap.vive', self.library)
            self.assertIn(caught.exception.code, ('S_LIBRARY','S_VIEW'))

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
