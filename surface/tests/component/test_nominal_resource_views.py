"""Opaque resource views reuse genuine checked deque carriers and exact Source types."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core/std/owned_deque.vive'
HEADER = '''module nominal_views;
pub domain Count=0..4;
pub domain Item=0..63;
pub domain Done=0..0;
pub resource Queue using finish;
pub open(cap:Count)->Result[Queue,Done] = deque_init[word];
pub push(edit queue:Queue,item:Item)->Result[Done,Done] = deque_push_back[word];
pub pop(edit queue:Queue)->Result[Item,Done] = deque_pop_front[word];
pub finish(take queue:Queue)->Result[Done,Done] = deque_drop[word];
pub length(view renamed:Queue)->Result[Count,Done] = deque_len_ref[word];
pub capacity(view renamed:Queue)->Result[Count,Done] = deque_capacity_ref[word];
'''
RUN = '''pub run(cap:Count,value:Item)->Result[Count,Done] {
 match open(cap) {
  Err(code)=>return Err(code);
  Ok(queue)=>{
   pushed:=push(queue,value);
   observed:=length(queue);
   room:=capacity(queue);
   popped:=pop(queue);
   closed:=finish(queue);
   return observed;
  }
 }
}
'''


class NominalResourceViews(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-nominal-view-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, source, library=None):
        return load(self.directory/'probe.vive', library or self.library, source=source)

    def test_genuine_opaque_deque_API_and_both_Core_modes(self):
        checked = self.checked(HEADER+RUN)
        nominal = next(n for n in self.library.interface['nominals'] if n['name'] == 'Deque')
        self.assertFalse(nominal['hostOwned'])
        self.assertFalse(nominal['constructible'])
        self.assertIsNone(nominal.get('anchor'))
        self.assertIsNone(nominal.get('pairedRoots'))
        self.assertEqual(set(checked.observation['owner_types'].values()), {'Deque<word>'})
        for name, callee in [('length', 'deque_len_ref<word>'), ('capacity', 'deque_capacity_ref<word>')]:
            with self.subTest(name=name):
                fn = checked.api(name)['functions'][name]
                self.assertEqual(fn['parameters'], [['renamed', 'nominal_views.Queue']])
                self.assertEqual(fn['access'], {'renamed': 'view'})
                self.assertEqual(fn['result'], {'Result': ['nominal_views.Count', 'nominal_views.Done']})
                self.assertTrue(fn['surface_only'])
                plan = checked.observation['providers'][name]
                self.assertEqual(plan['callee'], callee)
                self.assertEqual(plan['inputs'], [0])
                self.assertEqual(plan['ownerViews'], [0])
                self.assertEqual(plan['formals'][0]['ty'],
                                 {'kind': 'ref', 'element': {'kind': 'nominal', 'name': 'Deque',
                                                          'arguments': [{'kind': 'word'}]}})
                self.assertEqual(plan['ok'], {'outputs': [1], 'singleton': None})
                self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
                with self.assertRaises(Diagnostic) as caught:
                    export(checked, name)
                self.assertEqual(caught.exception.code, 'S_ENTRY')
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            self.assertIn('ref.local ', core)
            self.assertIn(':ref<Deque<word>>', core)
            path = self.directory/(mode+'.vive')
            path.write_text(core)
            self.core_admits(path)

    def test_shared_physical_carrier_keeps_Source_nominals_and_readonly_modes(self):
        twin = '''pub resource Twin using finish_twin;
pub finish_twin(take twin:Twin)->Result[Done,Done] = deque_drop[word];
pub length_twin(view renamed:Twin)->Result[Count,Done] = deque_len_ref[word];
'''
        checked = self.checked(HEADER+twin+RUN)
        self.assertEqual(set(checked.observation['owner_types'].values()), {'Deque<word>'})
        self.assertEqual(set(checked.observation['owner_types']),
                         {'nominal_views.Queue', 'nominal_views.Twin'})
        with self.assertRaises(Diagnostic) as caught:
            self.checked(HEADER+twin+RUN.replace('observed:=length(queue)', 'observed:=length_twin(queue)'))
        self.assertEqual(caught.exception.code, 'S_TYPE')
        helper = '''reader(edit original:Queue)->Result[Done,Done] { return push(original,1); }
'''
        self.checked(HEADER+helper+RUN)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(HEADER+helper.replace('reader(edit original:', 'reader(view original:')+RUN)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('view resource cannot be passed for edit or take', caught.exception.message)

    def test_negative_genuine_nominal_flags_preserve_ordinary_carrier_exclusions(self):
        self.checked(HEADER+RUN)
        word = {'kind': 'word'}
        for field, value in [('hostOwned', True), ('constructible', True),
                             ('anchor', word), ('pairedRoots', [word, word])]:
            data = deepcopy(self.library.interface)
            nominal = next(n for n in data['nominals'] if n['name'] == 'Deque')
            nominal[field] = deepcopy(value)
            library = Provider.for_source(CORE, data, self.directory)
            with self.subTest(field=field), self.assertRaises(Diagnostic) as caught:
                self.checked(HEADER+RUN, library)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_negative_genuine_reference_frames_cannot_escape_or_change_carrier(self):
        self.checked(HEADER+RUN)
        for change in ('wrong-carrier', 'not-retained', 'output-loan', 'borrowed-output'):
            data = deepcopy(self.library.interface)
            worker = next(p for p in data['procedures'] if p['name'] == 'deque_len_ref')
            reference = next(f for f in worker['formals'] if f['entry'])
            result = next(f for f in worker['formals'] if not f['entry'])
            if change == 'wrong-carrier':
                reference['ty'] = {'kind': 'ref', 'element': {'kind': 'buffer',
                                                            'element': {'kind': 'parameter', 'name': 'T'}}}
            elif change == 'not-retained': reference['err'] = False
            elif change == 'output-loan': result['loanFrom'] = reference['name']
            else:
                result['ty'] = {'kind': 'ref', 'element': {'kind': 'word'}}
            library = Provider.for_source(CORE, data, self.directory)
            with self.subTest(change=change), self.assertRaises(Diagnostic) as caught:
                self.checked(HEADER+RUN, library)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__':
    unittest.main()
