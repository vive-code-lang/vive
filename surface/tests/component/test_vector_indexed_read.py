"""Checked indexed word reads retain scalar inputs and never export loans."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core/std/vector_transfer.vive'
HEADER = '''module indexed_read;
pub domain Count=0..4;
pub domain Value=0..255;
pub domain Score=0..1024;
pub domain Done=0..0;
pub resource Numbers using release;
pub acquire(cap:Count)->Result[Numbers,Done] = vector_init[word];
pub release(take numbers:Numbers)->Result[Done,Done] = vector_drop[word];
pub push(edit numbers:Numbers,item:Value)->Result[Done,Done] = vector_push[word];
pub get(view renamed:Numbers,index:Count)->Result[Value,Done] = vector_read_word;
pub length(view renamed:Numbers)->Result[Count,Done] = vector_len[word];
pub capacity(view renamed:Numbers)->Result[Count,Done] = vector_capacity[word];
'''
RUN = '''pub run(index:Count)->Result[Score,Done] {
 match acquire(2) {
  Err(code)=>return Err(code);
  Ok(vec)=>{
   pushed:=push(vec,11);
   result:=get(vec,index);
   after_index:=index;
   closed:=release(vec);
   match result {
    Ok(saved)=>return Ok(Score(saved)+Score(after_index));
    Err(code)=>return Err(code);
   }
  }
 }
}
'''


class VectorIndexedRead(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-indexed-read-tests-')
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name)
        cls._provider = None

    def setUp(self):
        if type(self)._provider is None:
            type(self)._provider = self.provider(CORE, self.directory)
        self.library = type(self)._provider

    def checked(self, text, library=None):
        return load(self.directory/'probe.vive', library or self.library, source=text)

    def test_actual_checked_word_getter_query_has_no_escaping_result(self):
        run = subprocess.run([ROOT/'surface/vive', 'signature', CORE,
                              '--entry', 'vector_read_word'],
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, 0,
                         f'actual signature exit {run.returncode}\n{run.stdout}{run.stderr}')
        row, = json.loads(run.stdout)['signatures']
        self.assertEqual(row['name'], 'vector_read_word')
        self.assertTrue(row['public'])
        self.assertEqual(row['type_params'], [])
        self.assertEqual(row['parameters'],
                         [{'name': 'vec', 'type': 'ref<Vector<word>>', 'mode': 'read'},
                          {'name': 'index', 'type': 'word', 'mode': 'read'}])
        self.assertEqual(row['success'], [{'name': 'value', 'type': 'word'}])
        self.assertEqual(row['failure'], [])
        self.assertEqual(row['frame'],
                         {'entry': ['vec:ref<Vector<word>>', 'index:word', 'value?:word'],
                          'ok': ['vec:ref<Vector<word>>', 'index:word', 'value:word'],
                          'err': ['vec:ref<Vector<word>>', 'index:word']})
        worker, = [p for p in self.library.interface['procedures'] if p['name'] == 'vector_read_word']
        self.assertEqual(worker['params'], [])
        for formal in worker['formals']:
            self.assertIsNone(formal.get('loanFrom'))
            self.assertIsNone(formal.get('loanFromAny'))
            self.assertIsNone(formal.get('pairedFrom'))
        index, = [f for f in worker['formals'] if f['name'] == 'index']
        self.assertTrue(index['entry'] and index['ok'] and index['err'])

    def test_renamed_owner_scalar_after_call_zero_scalar_getters_and_Core_modes(self):
        checked = self.checked(HEADER+RUN)
        plan = checked.observation['providers']['get']
        self.assertEqual(plan['inputs'], [0,1])
        self.assertEqual(plan['ownerViews'], [0])
        self.assertEqual(plan['ok'], {'outputs': [2], 'singleton': None})
        self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
        for name in ('length', 'capacity'):
            old = checked.observation['providers'][name]
            self.assertEqual(old['inputs'], [0])
            self.assertEqual(old['ownerViews'], [0])
            self.assertEqual(old['ok'], {'outputs': [1], 'singleton': None})
            self.assertEqual(old['err'], {'outputs': [], 'singleton': 0})
        # Exact index is used again after the checked call, independently of its result.
        self.assertIn('after_index:=index;', RUN)
        for mode in ('inline', 'shared'):
            core, mapping = export(checked, 'run', calls=mode)
            self.assertTrue(mapping)
            self.assertIn('ref.local ', core)
            self.assertIn('call vector_read_word ', core)
            path = self.directory/(mode+'.vive')
            path.write_text(core)
            self.core_admits(path)
        reordered_source = HEADER.replace(
            'get(view renamed:Numbers,index:Count)',
            'get(index:Count,view renamed:Numbers)')+RUN.replace(
                'result:=get(vec,index);', 'result:=get(index,vec);')
        reordered = self.checked(reordered_source)
        reordered_plan = reordered.observation['providers']['get']
        self.assertEqual(reordered_plan['inputs'], [1,0])
        self.assertEqual(reordered_plan['ownerViews'], [0])
        for mode in ('inline', 'shared'):
            core, mapping = export(reordered, 'run', calls=mode)
            self.assertTrue(mapping)
            path = self.directory/('reordered-'+mode+'.vive')
            path.write_text(core)
            self.core_admits(path)
        public = load(ROOT/'surface/std/vector.vive', self.library)
        fn = public.api('get')['functions']['get']
        self.assertEqual(fn['parameters'], [['vec', 'std.vector.Vector'], ['index', 'std.vector.Count']])
        self.assertEqual(fn['access'], {'vec': 'view'})
        self.assertEqual(fn['result'], {'Result': ['std.vector.Value', 'std.vector.Empty']})
        self.assertTrue(fn['surface_only'])
        with self.assertRaises(Diagnostic) as caught:
            export(public, 'get')
        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_scalar_names_modes_and_extra_owner_keep_exact_mapping(self):
        self.checked(HEADER+RUN)
        signature = 'get(view renamed:Numbers,index:Count)'
        rows = [
            ('wrong-scalar-name', 'get(view renamed:Numbers,position:Count)', 'S_LIBRARY'),
            ('missing-scalar', 'get(view renamed:Numbers)', 'S_LIBRARY'),
            ('extra-scalar', 'get(view renamed:Numbers,index:Count,extra:Count)', 'S_LIBRARY'),
            ('edit-scalar', 'get(view renamed:Numbers,edit index:Count)', 'S_RESOURCE'),
            ('extra-owner', 'get(view renamed:Numbers,index:Count,view other:Numbers)', 'S_LIBRARY'),
        ]
        for name, replacement, code in rows:
            with self.subTest(name=name):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(HEADER.replace(signature, replacement)+RUN)
                self.assertEqual(caught.exception.code, code)

    def test_provider_can_consume_its_index_without_consuming_the_source_value(self):
        path = self.directory / 'reader.vive'
        path.write_text('import ' + os.path.relpath(CORE, path.parent.resolve()) + """
proc read_once in vec:ref<Vector<word>> index:word value?:word ok = value err vec
  call vector_read_word vec index value else refused
  return ok
refused:
  clear index
  return err
end
""")
        library = self.provider(path, self.directory)
        source = HEADER.replace('= vector_read_word;', '= read_once;') + """
pub score(index:Count)->Score {
  match acquire(1) {
    Err(_)=>return 0;
    Ok(vec)=>{
      pushed:=push(vec,11);
      result:=get(vec,index);
      closed:=release(vec);
      match result { Ok(v)=>return Score(v); Err(_)=>return Score(index); }
    }
  }
}
"""
        checked = self.checked(source, library)
        unit = self.directory / 'score.vive'
        for mode in ('inline', 'shared'):
            unit.write_text(export(checked, 'score', calls=mode)[0])
            for index, expected in [(0, 11), (3, 3)]:
                result = subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC', 'reference',
                                                  unit, 'surface_export', str(index)])
                self.assertEqual(json.loads(result)['result'], expected)

    def test_negative_mutations_of_genuine_projection_refuse_scalar_frame_changes(self):
        self.checked(HEADER+RUN)
        for change in ('renamed', 'missing', 'extra', 'escaping-output'):
            data = deepcopy(self.library.interface)
            worker = next(p for p in data['procedures'] if p['name'] == 'vector_read_word')
            index = next(f for f in worker['formals'] if f['name'] == 'index')
            if change == 'renamed': index['name'] = 'other_index'
            elif change == 'missing': worker['formals'].remove(index)
            elif change == 'extra':
                extra = deepcopy(index); extra['name'] = 'extra_index'; worker['formals'].append(extra)
            else:
                output = next(f for f in worker['formals'] if f['name'] == 'value')
                output['ty'] = {'kind': 'ref', 'element': {'kind': 'word'}}
                output['loanFrom'] = 'vec'
            library = Provider.for_source(CORE, data, self.directory)
            with self.subTest(change=change):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(HEADER+RUN, library)
                self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__':
    unittest.main()
