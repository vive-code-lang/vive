"""Public word deque contracts; independent ring histories live in stdlib/deque."""
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
LIBRARY = ROOT/'surface/std/deque.vive'
PACKET = ROOT/'surface/tests/stdlib/deque'
CORE = ROOT/'core/std/owned_deque.vive'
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
        names = {'init', 'push_front', 'push_back', 'pop_front', 'pop_back', 'len', 'capacity', 'release'}
        self.assertEqual(set(api['functions']), names | {'get'})
        for name in names:
            self.assertEqual(checked.api(name), frozen.api(name))
        self.assertEqual(api['resources'], ['std.deque.Deque'])
        for name in ('Count', 'Value'):
            self.assertEqual(api['domains']['std.deque.'+name], [0, '18446744073709551615'])
        for name in ('Done', 'Refused', 'Empty'):
            self.assertEqual(api['domains']['std.deque.'+name], [0,0])
        bindings = checked.observation['providers']
        for name in names:
            fn = api['functions'][name]
            parameters = [['cap', 'std.deque.Count']] if name == 'init' else [['deq', 'std.deque.Deque']]
            if name.startswith('push_'): parameters.append(['item', 'std.deque.Value'])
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
            self.assertEqual(plan['inputs'], [1] if name == 'init' else [0,1] if name.startswith('push_') else [0])
            if name in ('len', 'capacity'):
                self.assertEqual(plan['ownerViews'], [0])
            else: self.assertNotIn('ownerViews', plan)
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
