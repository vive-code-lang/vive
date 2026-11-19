"""Fresh resident word loans have lexical Source authority and ordered Core cleanup."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/resident-word-loans'
CORE = ROOT/'core/std/vector_transfer.vive'


class ResidentWordLoans(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resident-word-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider
        self.source = (PACKET/'candidate.vive').read_text()
        self.control = (PACKET/'control.vive').read_text()

    def checked(self, source=None, library=None):
        return load(self.directory/'probe.vive', library or self.library,
                    source=self.source if source is None else source)

    def replace_one(self, source, before, after):
        self.assertEqual(source.count(before), 1, before)
        return source.replace(before, after, 1)

    def refused(self, source, code='S_RESOURCE', message=None):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, code)
        if message is not None:
            self.assertIn(message, caught.exception.message)

    def test_real_catalog_mapping_keeps_resident_separate_and_default_key_absent(self):
        # provider() first Core-checks the real file, then reads its actual snapshot.
        raw = next(p for p in self.library.interface['procedures'] if p['name'] == 'vector_get')
        self.assertEqual(raw['params'], ['T'])
        self.assertEqual([f['name'] for f in raw['formals']], ['vec', 'index', 'item'])
        checked = self.checked()
        at = checked.observation['providers']['at']
        self.assertEqual(at['callee'], 'vector_get<word>')
        self.assertEqual(at['inputs'], [0, 1])
        self.assertEqual(at['ownerViews'], [0])
        self.assertEqual(at['resident'], {'role': 'Cell', 'parentInput': 0, 'reference': 0, 'output': 2})
        self.assertEqual(at['ok'], {'outputs': [2], 'singleton': None})
        self.assertEqual(at['err'], {'outputs': [], 'singleton': 0})
        reference, index, item = at['formals']
        self.assertEqual(reference['ty']['kind'], 'ref')
        for formal in (reference, index):
            self.assertTrue(formal['entry'] and formal['ok'] and formal['err'])
            self.assertIsNone(formal['loanFrom'])
        self.assertEqual(item['ty'], {'kind': 'ref', 'element': {'kind': 'word'}})
        self.assertFalse(item['entry'])
        self.assertTrue(item['ok'])
        self.assertFalse(item['err'])
        self.assertEqual(item['loanFrom'], 'vec')
        self.assertIsNone(item['loanFromAny'])
        self.assertIsNone(item['pairedFrom'])
        self.assertNotIn('Cell', checked.observation['owner_types'])
        for name, plan in self.checked(self.control).observation['providers'].items():
            with self.subTest(default=name):
                self.assertNotIn('resident', plan)

    def test_copied_and_loan_controls_keep_API_and_actual_Core_in_both_modes(self):
        copied = self.checked(self.control)
        resident = self.checked()
        self.assertEqual(copied.api('run'), resident.api('run'))
        api = resident.api('run')['functions']['run']
        self.assertEqual(api['parameters'], [['cap', 'Count'], ['item', 'Value'],
                                             ['index', 'Count'], ['replacement', 'Value']])
        self.assertEqual(api['result'], 'Report')
        for treatment, checked in [('copy', copied), ('resident', resident)]:
            for mode in ('inline', 'shared'):
                with self.subTest(treatment=treatment, mode=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    if treatment == 'resident':
                        self.assertIn('call vector_get<word> ', core)
                        self.assertIn('ref.word ', core)
                    target = self.directory/(treatment+'-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_direct_match_escape_and_exact_lexical_binder_fences(self):
        self.checked()
        renamed = self.source.replace('Ok(cell)', 'Ok(borrowed)').replace('cell.value', 'borrowed.value')
        self.assertEqual(self.checked(renamed).api('run'), self.checked().api('run'))
        stored = self.replace_one(self.source, 'match at(vec,index) {',
                                  'held:=at(vec,index);\n      match held {')
        self.refused(stored, message='direct lexical match')
        copied = self.replace_one(self.source, 'saved=Value(cell.value);',
                                  'alias:=cell; saved=Value(cell.value);')
        self.refused(copied)
        # An unused named binding is legal; discarding the linear payload is not.
        unused = self.source.replace('Value(cell.value)', 'item').replace('Small(cell.value)', 'Small(item)')
        self.checked(unused)
        self.refused(self.replace_one(unused, 'Ok(cell) => {', 'Ok(_) => {'))
        # The same genuine call cannot be forwarded as an ordinary helper result.
        forwarded = self.source+'\nforward(view vec:Vector,index:Count)->Result[Cell,Empty] { return at(vec,index); }\n'
        self.refused(forwarded, code='S_LIBRARY')

    def test_parent_edits_takes_returns_propagation_and_loops_wait_for_arm_end(self):
        self.checked()
        marker = '          saved=Value(cell.value);'
        for label, statement, message in [
            ('edit', 'changed:=replace(vec,index,replacement);', 'parent cannot be edited or taken'),
            ('take', 'closed:=release(vec);', 'parent cannot be edited or taken'),
        ]:
            with self.subTest(gate=label):
                self.refused(self.replace_one(self.source, marker, '          '+statement+'\n'+marker), message=message)
        self.refused(self.replace_one(self.source, '          if cap==3 { checked:=Small(cell.value); }',
            '          if cap==3 { checked:=Small(cell.value); }\n          if cap==2 { return Invalid(); }'),
            message='first resident arm must fall through')
        loop = 'while false { saved=saved; }'
        control = self.replace_one(self.source, '      if saved!=repeated || saved!=item',
                                   '      '+loop+'\n      if saved!=repeated || saved!=item')
        self.checked(control)
        self.refused(self.replace_one(self.source, marker, '          '+loop+'\n'+marker),
                     message='first resident arm must fall through')
        # A genuine Result context is needed to reach propagation admission.
        header = self.source[:self.source.index('pub sum Report')].replace(
            'domain Empty = 0..0;', 'pub domain Empty = 0..0;', 1)
        control = header+'''maybe(value:Value)->Result[Value,Empty] { return Ok(value); }
pub run(cap:Count,item:Value,index:Count,replacement:Value)->Result[Value,Empty] {
  match init(cap) {
    Err(_) => { return Err(0); }
    Ok(vec) => {
      match push(vec,item) { Err(_) => { closed:=release(vec); return Err(0); } Ok(_) => {} }
      saved:Value:=0;
      match at(vec,index) {
        Ok(cell) => { saved=Value(cell.value); }
        Err(_) => { closed:=release(vec); return Err(0); }
      }
      closed:=release(vec);
      after:=maybe(saved)?;
      return Ok(after);
    }
  }
}
'''
        self.checked(control)
        self.refused(self.replace_one(control, 'Ok(cell) => { saved=Value(cell.value); }',
            'Ok(cell) => { saved=Value(cell.value); inside:=maybe(saved)?; }'),
            message='propagation cannot exit an active lexical resident arm')

    def test_genuine_catalog_corruption_and_immediate_scalar_conversion_fences(self):
        self.checked()
        for change in ('mutable-parent', 'missing-origin', 'wrong-origin', 'alternative-origin',
                       'not-fresh', 'failure-output', 'wrong-element', 'parent-not-retained'):
            data = deepcopy(self.library.interface)
            worker = next(p for p in data['procedures'] if p['name'] == 'vector_get')
            reference, index, item = worker['formals']
            if change == 'mutable-parent':
                reference['ty'] = {'kind': 'mutslice', 'element': {'kind': 'parameter', 'name': 'T'}}
            elif change == 'missing-origin': item['loanFrom'] = None
            elif change == 'wrong-origin': item['loanFrom'] = index['name']
            elif change == 'alternative-origin':
                item['loanFrom'] = None; item['loanFromAny'] = [reference['name']]
            elif change == 'not-fresh': item['entry'] = True
            elif change == 'failure-output': item['err'] = True
            elif change == 'wrong-element':
                item['ty'] = {'kind': 'ref', 'element': {'kind': 'buffer',
                                                       'element': {'kind': 'parameter', 'name': 'T'}}}
            else: reference['err'] = False
            library = Provider.for_source(CORE, data, self.directory)
            with self.subTest(corruption=change), self.assertRaises(Diagnostic) as caught:
                self.checked(library=library)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')
        for replacement in ('saved=cell.value;', 'direct:Value:=cell.value; saved=direct;'):
            with self.subTest(projection=replacement):
                self.refused(self.replace_one(self.source, 'saved=Value(cell.value);', replacement),
                             code='S_UNSUPPORTED', message='immediate explicit domain conversion')
