"""Public word deque contracts; independent ring histories live in stdlib/deque."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile
import unittest

from benchmarks.build import lake_for
from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
LIBRARY = ROOT/'surface/std/deque.vive'
PACKET = ROOT/'surface/tests/stdlib/deque'
RESERVE = ROOT/'surface/tests/stdlib/deque-reserve'
EDITS = ROOT/'surface/tests/stdlib/deque-edits'
REMAINDER = ROOT/'surface/tests/stdlib/deque-remainder'
CORE = ROOT/'core/std/deque_into_iter.vive'
CALLER = '''module deque_client;
import std.deque as d;
pub sum Report { Observed(d.Value,d.Value,d.Count), Refused }
pub run(cap:d.Count,first:d.Value,second:d.Value)->Report {
  match d.init(cap) {
    Err(_) => { return Refused(); }
    Ok(deq) => {
      match d.push_back(deq,first) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(_) => {} }
      match d.push_front(deq,second) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(_) => {} }
      length:d.Count := 0; room:d.Count := 0;
      match d.len(deq) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(n) => { length=n; } }
      match d.capacity(deq) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(n) => { room=n; } }
      front:d.Value := 0; back:d.Value := 0;
      match d.pop_front(deq) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(n) => { front=n; } }
      match d.pop_back(deq) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(n) => { back=n; } }
      after:d.Count := 0;
      match d.len(deq) { Err(_) => { closed:=d.release(deq); return Refused(); } Ok(n) => { after=n; } }
      closed:=d.release(deq);
      if length!=2 || after!=0 { return Refused(); }
      return Observed(front,back,room);
    }
  }
}
'''


class StandardDeque(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-std-deque-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        (cls.directory/'std').mkdir()
        shutil.copy2(LIBRARY, cls.directory/'std/deque.vive')
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, source):
        return load(self.directory/'entry.vive', self.library, source=source)

    def test_frozen_prior_public_contracts_and_genuine_mapping(self):
        frozen = load(PACKET/'std/deque.vive', self.library)
        checked = load(LIBRARY, self.library)
        api = checked.api()
        names = {'init', 'push_front', 'push_back', 'pop_front', 'pop_back', 'len', 'capacity', 'release', 'reserve', 'reserve_exact', 'swap', 'remove', 'insert', 'swap_remove_front', 'swap_remove_back', 'rotate_left', 'rotate_right', 'make_contiguous', 'truncate', 'clear', 'resize', 'drain', 'drain_len', 'drain_next', 'drain_next_back', 'drain_finish_empty', 'release_drain', 'into_iter', 'into_next', 'into_next_back', 'into_len', 'release_into', 'iter', 'range', 'iter_len', 'iter_next', 'iter_next_back'}
        self.assertEqual(set(api['functions']), names | {'get'})
        # The frozen candidate packet predates the later members; their
        # shapes are pinned individually in their slice tests.
        for name in names - {'reserve', 'reserve_exact', 'swap', 'remove', 'insert', 'swap_remove_front', 'swap_remove_back', 'rotate_left', 'rotate_right', 'make_contiguous', 'truncate', 'clear', 'resize', 'drain', 'drain_len', 'drain_next', 'drain_next_back', 'drain_finish_empty', 'release_drain', 'into_iter', 'into_next', 'into_next_back', 'into_len', 'release_into', 'iter', 'range', 'iter_len', 'iter_next', 'iter_next_back'}:
            self.assertEqual(checked.api(name), frozen.api(name))
        self.assertEqual(set(api['resources']), {'std.deque.Deque', 'std.deque.Drain', 'std.deque.IntoIter', 'std.deque.Iter'})
        for name in ('Count', 'Value'):
            self.assertEqual(api['domains']['std.deque.'+name], [0, '18446744073709551615'])
        for name in ('Done', 'Refused', 'Empty'):
            self.assertEqual(api['domains']['std.deque.'+name], [0,0])
        bindings = checked.observation['providers']
        for name in names - {'swap', 'remove', 'insert', 'swap_remove_front', 'swap_remove_back', 'rotate_left', 'rotate_right', 'make_contiguous', 'truncate', 'clear', 'resize', 'drain', 'drain_len', 'drain_next', 'drain_next_back', 'drain_finish_empty', 'release_drain', 'into_iter', 'into_next', 'into_next_back', 'into_len', 'release_into', 'iter', 'range', 'iter_len', 'iter_next', 'iter_next_back'}:
            fn = api['functions'][name]
            parameters = [['cap', 'std.deque.Count']] if name == 'init' else [['deq', 'std.deque.Deque']]
            if name.startswith('push_'): parameters.append(['item', 'std.deque.Value'])
            if name.startswith('reserve'): parameters.append(['additional', 'std.deque.Count'])
            self.assertEqual(fn['parameters'], parameters)
            access = {} if name == 'init' else {'deq': 'view' if name in ('len', 'capacity') else 'take' if name == 'release' else 'edit'}
            self.assertEqual(fn.get('access', {}), access)
            result = ['std.deque.Done', 'std.deque.Refused']
            if name == 'init': result = ['std.deque.Deque', 'std.deque.Refused']
            elif name.startswith('pop_'): result = ['std.deque.Value', 'std.deque.Empty']
            elif name in ('len', 'capacity'): result = ['std.deque.Count', 'std.deque.Refused']
            elif name == 'release': result = ['std.deque.Done', 'std.deque.Done']
            self.assertEqual(fn['result'], {'Result': result})
            self.assertTrue(fn['surface_only'])
            target = {'release': 'deque_drop', 'len': 'deque_len_ref', 'capacity': 'deque_capacity_ref'}.get(name, 'deque_'+name)
            plan = bindings[name]
            self.assertEqual(plan['callee'], target+'<word>')
            self.assertEqual(plan['inputs'], [1] if name == 'init' else [0,1] if name.startswith('push_') or name.startswith('reserve') else [0])
            if name in ('len', 'capacity'):
                self.assertEqual(plan['ownerViews'], [0])
            else: self.assertIsNone(plan.get('ownerViews'))
            if name == 'init': self.assertEqual(plan['ok'], {'outputs': [0], 'singleton': None})
            elif name.startswith('pop_') or name in ('len', 'capacity'):
                self.assertEqual(plan['ok'], {'outputs': [1], 'singleton': None})
            else: self.assertEqual(plan['ok'], {'outputs': [], 'singleton': 0})
            self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
            with self.assertRaises(Diagnostic) as caught:
                export(checked, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_scalar_caller_uses_all_operations_in_both_Core_modes(self):
        checked = self.checked(CALLER)
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            self.assertIn('ref.local ', core)
            self.assertIn(':ref<Deque<word>>', core)
            for target in ('deque_push_front', 'deque_push_back', 'deque_pop_front', 'deque_pop_back'):
                self.assertIn('call '+target+'<word> ', core)
            path = self.directory/(mode+'.vive')
            path.write_text(core)
            self.core_admits(path)


    def test_reserve_verbs_retain_the_ring_across_rehash_and_refusal(self):
        checked = load(LIBRARY, self.library)
        for name in ('reserve', 'reserve_exact'):
            fn = checked.api(name)['functions'][name]
            self.assertEqual(fn['parameters'], [['deq','std.deque.Deque'], ['additional','std.deque.Count']])
            self.assertEqual(fn['access'], {'deq':'edit'})
            self.assertEqual(fn['result'], {'Result':['std.deque.Done','std.deque.Refused']})
            self.assertTrue(fn['surface_only'])
            plan = checked.observation['providers'][name]
            self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
            self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
            owner, scalar = plan['formals']
            self.assertTrue(owner['entry'] and owner['ok'] and owner['err'])
            # The Core verbs declare ordinary retained scalars: live on entry,
            # ok and err.
            self.assertTrue(scalar['entry'] and scalar['ok'] and scalar['err'])
            with self.assertRaises(Diagnostic) as caught:
                export(checked, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((RESERVE/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        expected = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                     'elements_held':0, 'fault':None}
                    for case, attempt in zip(cases, (2,1,2,1,1,1))]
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
            shutil.copy2(LIBRARY, root/'std/deque.vive')
            shutil.copy2(RESERVE/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call deque_reserve<word> ', core)
                    self.assertIn('call deque_reserve_exact<word> ', core)
                    target = self.directory/('reserve-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], expected)


    def test_edit_verbs_swap_remove_and_insert_keep_their_contracts(self):
        checked = load(LIBRARY, self.library)
        expected = {
            'swap': ('deque_swap<word>', [0,1,2], [['deq','std.deque.Deque'], ['left','std.deque.Count'], ['right','std.deque.Count']]),
            'remove': ('deque_remove<word>', [0,1], [['deq','std.deque.Deque'], ['index','std.deque.Count']]),
            'insert': ('deque_insert<word>', [0,1,2], [['deq','std.deque.Deque'], ['index','std.deque.Count'], ['item','std.deque.Value']]),
        }
        for name, (callee, inputs, parameters) in expected.items():
            fn = checked.api(name)['functions'][name]
            self.assertEqual(fn['parameters'], parameters)
            self.assertEqual(fn['access'], {'deq':'edit'})
            if name == 'remove':
                self.assertEqual(fn['result'], {'Result':['std.deque.Value','std.deque.Empty']})
            else:
                self.assertEqual(fn['result'], {'Result':['std.deque.Done','std.deque.Refused']})
            self.assertTrue(fn['surface_only'])
            plan = checked.observation['providers'][name]
            self.assertEqual(plan['callee'], callee)
            self.assertEqual(plan['inputs'], inputs)
            if name == 'remove':
                self.assertEqual(plan['ok'], {'outputs':[2],'singleton':None})
            else:
                self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
            self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
            for formal in plan['formals']:
                if name == 'insert' and formal['name'] == 'item':
                    self.assertTrue(formal['entry'] and formal['err'] and not formal['ok'])
                elif formal['entry']:
                    self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
                else:
                    self.assertFalse(formal['entry'] or formal['err'])
                    self.assertTrue(formal['ok'])
            with self.assertRaises(Diagnostic) as caught:
                export(checked, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((EDITS/'CASES.json').read_text())
        arguments = [','.join(map(str, case['inputs']))+'/'+str(case['deny_allocation']) for case in cases]
        reference = ROOT/'surface/tests/collections/vector/Reference.lean'
        rows = [{'status':'returned', 'words':case['words'], 'allocation_attempts':attempt,
                 'elements_held':0, 'fault':None}
                for case, attempt in zip(cases, (1,1,2,1,1,1,1))]
        def interpreter_stack():
            import resource
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            ceiling = 64<<20 if hard == resource.RLIM_INFINITY else min(64<<20, hard)
            resource.setrlimit(resource.RLIMIT_STACK, (ceiling, hard))
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/deque.vive')
            shutil.copy2(EDITS/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    self.assertIn('call deque_swap<word> ', core)
                    self.assertIn('call deque_remove<word> ', core)
                    self.assertIn('call deque_insert<word> ', core)
                    target = self.directory/('edits-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], rows)


    def test_remainder_verbs_rotate_swap_remove_truncate_and_clear(self):
        checked = load(LIBRARY, self.library)
        expected = {
            'swap_remove_front': ('deque_swap_remove_front<word>', [0,1], [['deq','std.deque.Deque'], ['index','std.deque.Count']]),
            'swap_remove_back': ('deque_swap_remove_back<word>', [0,1], [['deq','std.deque.Deque'], ['index','std.deque.Count']]),
            'rotate_left': ('deque_rotate_left<word>', [0,1], [['deq','std.deque.Deque'], ['count','std.deque.Count']]),
            'rotate_right': ('deque_rotate_right<word>', [0,1], [['deq','std.deque.Deque'], ['count','std.deque.Count']]),
            'make_contiguous': ('deque_make_contiguous<word>', [0], [['deq','std.deque.Deque']]),
            'truncate': ('deque_truncate<word>', [0,1], [['deq','std.deque.Deque'], ['length','std.deque.Count']]),
            'clear': ('deque_clear<word>', [0], [['deq','std.deque.Deque']]),
        }
        for name, (callee, inputs, parameters) in expected.items():
            fn = checked.api(name)['functions'][name]
            self.assertEqual(fn['parameters'], parameters)
            self.assertEqual(fn['access'], {'deq':'edit'})
            if name.startswith('swap_remove'):
                self.assertEqual(fn['result'], {'Result':['std.deque.Value','std.deque.Empty']})
            else:
                self.assertEqual(fn['result'], {'Result':['std.deque.Done','std.deque.Refused']})
            self.assertTrue(fn['surface_only'])
            plan = checked.observation['providers'][name]
            self.assertEqual(plan['callee'], callee)
            self.assertEqual(plan['inputs'], inputs)
            if name.startswith('swap_remove'):
                self.assertEqual(plan['ok'], {'outputs':[2],'singleton':None})
            else:
                self.assertEqual(plan['ok'], {'outputs':[],'singleton':0})
            self.assertEqual(plan['err'], {'outputs':[],'singleton':0})
            for formal in plan['formals']:
                if formal['entry']:
                    self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
                else:
                    self.assertFalse(formal['entry'] or formal['err'])
                    self.assertTrue(formal['ok'])
            with self.assertRaises(Diagnostic) as caught:
                export(checked, name)
            self.assertEqual(caught.exception.code, 'S_ENTRY')
        cases = json.loads((REMAINDER/'CASES.json').read_text())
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
            shutil.copy2(LIBRARY, root/'std/deque.vive')
            shutil.copy2(REMAINDER/'application.vive', root/'application.vive')
            checked = load(root/'application.vive', self.library)
            for mode in ('inline','shared'):
                with self.subTest(calls=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    for callee in ('call deque_swap_remove_front<word> ', 'call deque_swap_remove_back<word> ',
                                   'call deque_rotate_left<word> ', 'call deque_rotate_right<word> ',
                                   'call deque_make_contiguous<word> ', 'call deque_truncate<word> ',
                                   'call deque_clear<word> '):
                        self.assertIn(callee, core)
                    target = self.directory/('remainder-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)
                    result = subprocess.run([lake_for(ROOT/'core', None), '-d', ROOT/'core',
                        'env', 'lean', '--run', reference, target, *arguments],
                        capture_output=True, text=True, timeout=120, preexec_fn=interpreter_stack)
                    self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
                    self.assertEqual([json.loads(row) for row in result.stdout.splitlines()], rows)

    def test_same_carrier_nominals_defining_module_and_readonly_guards(self):
        (self.directory/'mirror.vive').write_text(LIBRARY.read_text().replace('module std.deque;', 'module mirror;'))
        resource_control = '''module nominal_client; import std.deque as d; import mirror as m;
pub probe()->d.Count { match m.init(0) {
 Err(_) => {return 0;}
 Ok(q) => {got:=m.pop_front(q); closed:=m.release(q); return 0;}
} }
'''
        self.checked(resource_control)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(resource_control.replace('got:=m.pop_front(q)', 'got:=d.pop_front(q)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')
        count_control = '''module nominal_count; import std.deque as d; import mirror as m;
pub probe(cap:d.Count)->d.Count {match d.init(cap) {
 Err(_) => {return 0;} Ok(q) => {closed:=d.release(q); return 0;}
}}
'''
        self.checked(count_control)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(count_control.replace('probe(cap:d.Count)', 'probe(cap:m.Count)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')
        helper = '''module read_client; import std.deque as d;
reader(edit q:d.Deque)->Result[d.Done,d.Refused] {return d.push_back(q,1);}
pub probe()->d.Count {return 0;}
'''
        self.checked(helper)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(helper.replace('reader(edit q:', 'reader(view q:'))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('view resource cannot be passed for edit or take', caught.exception.message)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(helper+'\nforge(edit q:d.Deque,item:d.Value)->Result[d.Done,d.Refused] = deque_push_back[word];\n')
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')


if __name__ == '__main__':
    unittest.main()
