"""A concrete word replacement publishes a fresh result, not a live input."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core/std/vector_transfer.vive'
LIBRARY = ROOT/'surface/std/vector.vive'
PACKET = ROOT/'surface/tests/stdlib/vector-replace'
CALLER = '''module replace_client;
import std.vector as v;
pub sum Report { Replaced(v.Count,v.Value,v.Value), Refused(v.Count,v.Value), BuildRefused, Invalid }
pub run(index:v.Count,item:v.Value)->Report {
  match v.init(3) {
    Err(_) => {return BuildRefused();}
    Ok(vec) => {
      broken:=false;
      match v.push(vec,11) {Ok(_) => {} Err(_) => {broken=true;} }
      match v.push(vec,22) {Ok(_) => {} Err(_) => {broken=true;} }
      match v.push(vec,33) {Ok(_) => {} Err(_) => {broken=true;} }
      if broken {closed:=v.release(vec); return BuildRefused();}
      match v.replace(vec,index,item) {
        Err(_) => {closed:=v.release(vec); return Refused(index,item);}
        Ok(old) => {
          valid:=false;
          match v.get(vec,index) {Err(_) => {} Ok(value) => {valid=value==item;} }
          closed:=v.release(vec);
          if !valid {return Invalid();}
          return Replaced(index,item,old);
        }
      }
    }
  }
}
'''


class VectorReplace(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_actual_Core_value_formals_and_fresh_success_word(self):
        run = subprocess.run([ROOT/'surface/vive', 'signature', CORE, '--entry', 'vector_replace_word'],
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, 0, f'actual query exit {run.returncode}\n{run.stdout}{run.stderr}')
        row, = json.loads(run.stdout)['signatures']
        self.assertEqual(row['name'], 'vector_replace_word')
        self.assertEqual(row['type_params'], [])
        self.assertEqual(row['parameters'], [
            {'name': 'vec', 'type': 'Vector<word>', 'mode': 'edit'},
            {'name': 'index', 'type': 'word', 'mode': 'val'},
            {'name': 'item', 'type': 'word', 'mode': 'val'}])
        self.assertEqual(row['success'], [{'name': 'old', 'type': 'word'}])
        self.assertEqual(row['failure'], [])
        self.assertEqual(row['frame'], {
            'entry': ['vec:Vector<word>', 'val index:word', 'val item:word', 'old?:word'],
            'ok': ['vec:Vector<word>', 'index:word', 'item:word', 'old:word'],
            'err': ['vec:Vector<word>', 'index:word', 'item:word']})

    def test_literal_value_inputs_admit_when_actual_Core_can_write_back(self):
        source = """module literal_replace; import std.vector as v;
pub run()->Result[v.Value,v.Empty] {
  match v.init(1) {
    Err(_) => { return Err(0); }
    Ok(vec) => {
      match v.push(vec,11) {
        Err(_) => { closed:=v.release(vec); return Err(0); }
        Ok(_) => {}
      }
      result:=v.replace(vec,0,7);
      closed:=v.release(vec);
      return result;
    }
  }
}
"""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/vector.vive')
            provider = self.provider(CORE, root)
            checked = load(root/'caller.vive', provider, source=source)
            for mode in ('inline', 'shared'):
                with self.subTest(mode=mode):
                    core, mapping = export(checked, 'run', calls=mode)
                    self.assertTrue(mapping)
                    path = root/(mode+'.vive')
                    path.write_text(core)
                    self.core_admits(path)

    def test_Source_API_and_postcall_scalars_in_both_Core_modes(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root/'std').mkdir()
            shutil.copy2(LIBRARY, root/'std/vector.vive')
            provider = self.provider(CORE, root)
            module = load(LIBRARY, provider)
            frozen = load(PACKET/'std/vector.vive', provider)
            self.assertEqual(module.api('replace'), frozen.api('replace'))
            self.assertEqual(module.observation['providers']['replace'], frozen.observation['providers']['replace'])
            fn = module.api('replace')['functions']['replace']
            self.assertEqual(fn['parameters'], [['vec', 'std.vector.Vector'],
                                               ['index', 'std.vector.Count'], ['item', 'std.vector.Value']])
            self.assertEqual(fn['access'], {'vec': 'edit'})
            self.assertEqual(fn['result'], {'Result': ['std.vector.Value', 'std.vector.Empty']})
            self.assertTrue(fn['surface_only'])
            plan = module.observation['providers']['replace']
            self.assertEqual(plan['callee'], 'vector_replace_word')
            self.assertEqual(plan['inputs'], [0,1,2])
            self.assertEqual(plan['ok'], {'outputs': [3], 'singleton': None})
            self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
            self.assertNotIn('ownerViews', plan)
            self.assertFalse(plan['formals'][3]['entry'])
            self.assertTrue(plan['formals'][1]['valueInput'])
            self.assertTrue(plan['formals'][2]['valueInput'])
            with self.assertRaises(Diagnostic) as caught:
                export(module, 'replace')
            self.assertEqual(caught.exception.code, 'S_ENTRY')
            checked = load(root/'caller.vive', provider, source=CALLER)
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                self.assertIn('call vector_replace_word ', core)
                path = root/(mode+'.vive')
                path.write_text(core)
                self.core_admits(path)
            control = '''module readonly_client; import std.vector as v;
reader(edit vec:v.Vector,index:v.Count,item:v.Value)->Result[v.Value,v.Empty] {return v.replace(vec,index,item);}
pub probe()->v.Count {return 0;}
'''
            load(root/'control.vive', provider, source=control)
            with self.assertRaises(Diagnostic) as caught:
                load(root/'refused.vive', provider, source=control.replace('reader(edit vec:', 'reader(view vec:'))
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('view resource cannot be passed for edit or take', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
