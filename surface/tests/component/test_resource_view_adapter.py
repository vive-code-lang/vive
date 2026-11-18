"""Checked resource-reference adaptation; native behavior has a separate packet."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core/std/vector_transfer.vive'
HEADER = '''module resource_view;
pub domain Count=0..4;
pub domain Done=0..0;
pub resource Numbers using release;
pub acquire(cap:Count)->Result[Numbers,Done] = vector_init[word];
pub release(take numbers:Numbers)->Result[Done,Done] = vector_drop[word];
pub push(edit numbers:Numbers,item:Count)->Result[Done,Done] = vector_push[word];
pub measure(view renamed:Numbers)->Result[Count,Done] = vector_len[word];
'''
RUN = '''pub run()->Result[Count,Done] {
 match acquire(2) {
  Err(code)=>return Err(code);
  Ok(vec)=>{ result:=measure(vec); closed:=release(vec); return result; }
 }
}
'''
# Exact public Source actor independently admitted by Root before the change.
OLD_READONLY_PROBE = '''module view_probe;
domain Count=0..4;
domain Done=0..0;
resource Numbers using release;
acquire(cap:Count)->Result[Numbers,Done] = vector_init[word];
release(take numbers:Numbers)->Result[Done,Done] = vector_drop[word];
push(edit numbers:Numbers,item:Count)->Result[Done,Done] = vector_push[word];
reader(view vec:Numbers)->Result[Done,Done] { return push(vec,1); }
pub run()->Result[Done,Done] {
 match acquire(2) {
  Err(code)=>return Err(code);
  Ok(vec)=>{ result:=reader(vec); closed:=release(vec); return result; }
 }
}
'''


class ResourceViewAdapter(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resource-view-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._checked_provider = None

    def setUp(self):
        if type(self)._checked_provider is None:
            type(self)._checked_provider = self.provider(CORE, self.directory)
        self.library = type(self)._checked_provider

    def checked(self, source, library=None, name='probe.vive'):
        return load(self.directory/name, library or self.library, source=source)

    def test_public_logical_API_exact_adapter_and_both_Core_modes(self):
        checked = self.checked(HEADER+RUN)
        api = checked.api('measure')
        fn = api['functions']['measure']
        self.assertEqual(fn['parameters'], [['renamed', 'resource_view.Numbers']])
        self.assertEqual(fn['access'], {'renamed': 'view'})
        self.assertEqual(fn['result'], {'Result': ['resource_view.Count', 'resource_view.Done']})
        binding = checked.observation['providers']['measure']
        self.assertEqual(binding['callee'], 'vector_len<word>')
        self.assertEqual(binding['inputs'], [0])
        self.assertEqual(binding['ownerViews'], [0])
        self.assertEqual(binding['formals'][0]['ty'],
                         {'kind': 'ref', 'element': {'kind': 'buffer', 'element': {'kind': 'word'}}})
        self.assertEqual(binding['ok'], {'outputs': [1], 'singleton': None})
        self.assertEqual(binding['err'], {'outputs': [], 'singleton': 0})
        self.assertNotIn('ownerViews', checked.observation['providers']['push'])
        with self.assertRaises(Diagnostic) as caught:
            export(checked, 'measure')
        self.assertEqual(caught.exception.code, 'S_ENTRY')
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            self.assertIn('ref.local ', core)
            self.assertIn(':ref<buffer<word>>', core)
            target = self.directory/('adapter-'+mode+'.vive')
            target.write_text(core)
            # Admission checks both exit paths close the parent loan before release.
            self.core_admits(target)

    def test_declared_modes_extra_input_and_owner_result_do_not_widen(self):
        self.checked(HEADER+RUN)
        variants = [
            HEADER.replace('measure(view renamed:', 'measure(edit renamed:'),
            HEADER.replace('measure(view renamed:', 'measure(take renamed:'),
            HEADER.replace('measure(view renamed:', 'measure(renamed:'),
            HEADER.replace('measure(view renamed:Numbers)', 'measure(view renamed:Numbers,edit other:Numbers)'),
            HEADER.replace('measure(view renamed:Numbers)->Result[Count,Done]',
                           'measure(view renamed:Numbers)->Result[Numbers,Done]'),
        ]
        for index, source in enumerate(variants):
            with self.subTest(index=index), self.assertRaises(Diagnostic) as caught:
                self.checked(source+RUN)
            # The existing two-owner header cap precedes provider mapping.
            self.assertEqual(caught.exception.code, 'S_RESOURCE' if index == 3 else 'S_LIBRARY')

    def test_actual_projection_mutations_refuse_without_positive_fabrication(self):
        self.checked(HEADER+RUN)
        for change in ('not-retained', 'wrong-referent', 'escaping-loan', 'borrowed-output', 'extra-live'):
            data = deepcopy(self.library.interface)
            worker = next(p for p in data['procedures'] if p['name'] == 'vector_len')
            reference = next(f for f in worker['formals'] if f['entry'])
            output = next(f for f in worker['formals'] if not f['entry'])
            if change == 'not-retained': reference['err'] = False
            elif change == 'wrong-referent': reference['ty'] = {'kind': 'ref', 'element': {'kind': 'word'}}
            elif change == 'escaping-loan': reference['loanFrom'] = reference['name']
            elif change == 'borrowed-output': output['ty'] = deepcopy(reference['ty'])
            else:
                extra = deepcopy(reference); extra['name'] = 'extra'; worker['formals'].append(extra)
            library = Provider.for_source(CORE, data, self.directory)
            with self.subTest(change=change), self.assertRaises(Diagnostic) as caught:
                self.checked(HEADER+RUN, library)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_exact_prechange_view_to_edit_probe_and_edit_control(self):
        control = OLD_READONLY_PROBE.replace('reader(view vec:', 'reader(edit vec:')
        self.checked(control)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(OLD_READONLY_PROBE)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('view resource cannot be passed for edit or take', caught.exception.message)

    def test_qualified_helper_preserves_original_formal_mode(self):
        bag = HEADER.replace('module resource_view;', 'module bag;')+'''
pub reader(edit original:Numbers)->Result[Count,Done] {
  unused:=push(original,1);
  return measure(original);
}
'''
        (self.directory/'bag.vive').write_text(bag)
        source = '''module client;
import bag;
relay(edit renamed:bag.Numbers)->Result[bag.Count,bag.Done] { return bag.reader(renamed); }
pub run()->Result[bag.Count,bag.Done] {
 match bag.acquire(2) {
  Err(code)=>return Err(code);
  Ok(vec)=>{ result:=relay(vec); closed:=bag.release(vec); return result; }
 }
}
'''
        self.checked(source)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source.replace('relay(edit renamed:', 'relay(view renamed:'))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('view resource cannot be passed for edit or take', caught.exception.message)

    def test_view_to_view_calls_admit_and_nominal_actuals_remain_exact(self):
        source = HEADER+'''reader(view original:Numbers)->Result[Count,Done] { return measure(original); }
'''+RUN.replace('result:=measure(vec)', 'result:=reader(vec)')
        self.checked(source)
        extended = HEADER+'''resource Other using release_other;
release_other(take other:Other)->Result[Done,Done] = vector_drop[word];
other_measure(view other:Other)->Result[Count,Done] = vector_len[word];
'''+RUN.replace('result:=measure(vec)', 'result:=other_measure(vec)')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(extended)
        self.assertEqual(caught.exception.code, 'S_TYPE')


if __name__ == '__main__':
    unittest.main()
