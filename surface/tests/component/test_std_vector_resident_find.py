"""Production find dogfoods private loans without changing public query contracts."""
from contextlib import contextmanager
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.native import export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/stdlib/vector-find-resident'
OLD = ROOT/'surface/tests/stdlib/vector-find'
LIBRARY = ROOT/'surface/std/vector.vive'
CORE = ROOT/'core/std/vector_transfer.vive'
APPEND_CLIENT = '''module production_append_client;
import std.vector as v;
pub run(first:v.Value,second:v.Value)->Result[v.Value,v.Empty] {
  match v.init(2) {
    Err(_) => { return Err(0); }
    Ok(vec) => {
      match v.init(2) {
        Err(_) => { closed:=v.release(vec); return Err(0); }
        Ok(donor) => {
          match v.push(vec,first) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(_) => {}
          }
          match v.push(donor,second) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(_) => {}
          }
          match v.append(vec,donor) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(_) => {}
          }
          match v.len(donor) {
            Err(_) => { b:=v.release(donor); a:=v.release(vec); return Err(0); }
            Ok(n) => { if n!=0 { b:=v.release(donor); a:=v.release(vec); return Err(0); } }
          }
          result:=v.get(vec,1);
          b:=v.release(donor);
          a:=v.release(vec);
          return result;
        }
      }
    }
  }
}
'''


class StandardVectorResidentFind(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory(prefix='vive-resident-find-tests-')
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

    def test_frozen_vendor_selected_public_APIs_and_get_mapping_stay_unchanged(self):
        copied = load(PACKET/'control/std/vector.vive', self.library)
        production = load(LIBRARY, self.library)
        frozen = load(PACKET/'candidate/std/vector.vive', self.library)
        self.assertEqual(frozen.api(), copied.api())
        for name in copied.api()['functions']:
            self.assertEqual(production.api(name), copied.api(name))
        self.assertEqual(production.api('find'), copied.api('find'))
        self.assertEqual(production.api('get'), copied.api('get'))
        self.assertEqual(production.observation['providers']['get'], copied.observation['providers']['get'])
        get_line = b'pub get(view vec:Vector,index:Count)->Result[Value,Empty] = vector_read_word;\n'
        self.assertEqual(LIBRARY.read_bytes().count(get_line), 1)
        plan = production.observation['providers']['find_word']
        self.assertEqual(plan['callee'], 'vector_get<word>')
        self.assertEqual(plan['resident'], {'role': 'std.vector.FindWord', 'parentInput': 0,
                                           'reference': 0, 'output': 2})
        self.assertNotIn('std.vector.FindWord', production.api()['resources'])
        self.assertNotIn('find_word', production.api()['functions'])

    def test_original_eight_histories_and_actors_are_reused_with_both_Core_modes(self):
        current = json.loads((PACKET/'CASES.json').read_text())
        prior = json.loads((OLD/'CASES.json').read_text())
        self.assertEqual(current['cases'], prior['cases'])
        self.assertEqual(len(current['cases']), 8)
        expected = None
        for treatment in ('control', 'candidate'):
            self.assertEqual((PACKET/treatment/'application.vive').read_bytes(),
                             (OLD/'application.vive').read_bytes())
            with self.tree(treatment) as root:
                checked = load(root/'application.vive', self.library)
                if expected is None: expected = checked.api('run')
                else: self.assertEqual(checked.api('run'), expected)
                for mode in ('inline', 'shared'):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    if treatment == 'candidate':
                        self.assertIn('call vector_get<word> ', core)
                        self.assertIn('ref.word ', core)
                    target = self.directory/(treatment+'-'+mode+'.vive')
                    target.write_text(core)
                    self.core_admits(target)

    def test_production_find_does_not_reduce_two_owner_append_admission(self):
        # A count form inside the globally profiled production library would
        # select ownerLimit1 for this unrelated two-owner client. Keep while.
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/vector.vive')
            checked = load(root/'append.vive', self.library, source=APPEND_CLIENT)
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                self.assertIn('call vector_append<word> ', core)
                target = self.directory/('append-'+mode+'.vive')
                target.write_text(core)
                self.core_admits(target)
