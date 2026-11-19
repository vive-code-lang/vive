"""Exact indexed-mutation APIs; runtime checks scalar snapshots and contents."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
LIBRARY = ROOT/'surface/std/vector.vive'
PACKET = ROOT/'surface/tests/stdlib/vector-mutations'
CORE = ROOT/'core/std/vector_transfer.vive'


class StandardVectorMutations(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_actual_Core_modes_and_word_exit_masks(self):
        for name in ('insert', 'remove', 'swap_remove'):
            run = subprocess.run([ROOT/'surface/vive', 'signature', CORE,
                                  '--entry', 'vector_'+name+'<word>'],
                                 capture_output=True, text=True, timeout=120)
            self.assertEqual(run.returncode, 0,
                             f'actual signature exit {run.returncode}\n{run.stdout}{run.stderr}')
            row, = json.loads(run.stdout)['signatures']
            self.assertEqual(row['name'], 'vector_'+name+'<word>')
            self.assertTrue(row['public'])
            self.assertEqual(row['type_params'], [])
            parameters = [{'type': 'Vector<word>', 'name': 'vec', 'mode': 'edit'},
                          {'type': 'word', 'name': 'index',
                           'mode': 'read' if name == 'insert' else 'edit'}]
            if name == 'insert':
                parameters.append({'type': 'word', 'name': 'item', 'mode': 'take'})
                self.assertEqual(row['success'], [])
                self.assertEqual(row['failure'], [{'type': 'word', 'name': 'item'}])
                self.assertEqual(row['frame'],
                                 {'entry': ['vec:Vector<word>', 'index:word', 'item:word'],
                                  'ok': ['vec:Vector<word>', 'index:word'],
                                  'err': ['vec:Vector<word>', 'index:word', 'item:word']})
            else:
                self.assertEqual(row['success'], [{'type': 'word', 'name': 'item'}])
                self.assertEqual(row['failure'], [])
                self.assertEqual(row['frame'],
                                 {'entry': ['vec:Vector<word>', 'index:word', 'item?:word'],
                                  'ok': ['vec:Vector<word>', 'index:word', 'item:word'],
                                  'err': ['vec:Vector<word>', 'index:word']})
            self.assertEqual(row['parameters'], parameters)

    def test_new_vendor_public_APIs_and_genuine_provider_mapping(self):
        # Keep the immutable old vendor as a checked API/provider control.
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(CORE, Path(temporary))
            checked = load(LIBRARY, provider)
            frozen = load(PACKET/'std/vector.vive', provider)
            for name in ('insert', 'remove', 'swap_remove'):
                with self.subTest(name=name):
                    self.assertEqual(checked.api(name), frozen.api(name))
                    self.assertEqual(checked.observation['providers'][name], frozen.observation['providers'][name])
                    fn = checked.api(name)['functions'][name]
                    parameters = [['vec', 'std.vector.Vector'], ['index', 'std.vector.Count']]
                    if name == 'insert': parameters.append(['item', 'std.vector.Value'])
                    self.assertEqual(fn['parameters'], parameters)
                    # Core edit-index/take-item never grant Source scalar mutation.
                    self.assertEqual(fn['access'], {'vec': 'edit'})
                    result = ['std.vector.Done', 'std.vector.Refused'] if name == 'insert' else [
                        'std.vector.Value', 'std.vector.Empty']
                    self.assertEqual(fn['result'], {'Result': result})
                    self.assertTrue(fn['surface_only'])
                    plan, = [p for p in checked.observation['providers'].values()
                             if p['callee'] == 'vector_'+name+'<word>']
                    self.assertEqual(plan['inputs'], [0,1,2] if name == 'insert' else [0,1])
                    self.assertNotIn('ownerViews', plan)
                    self.assertEqual(plan['ok'], {'outputs': [], 'singleton': 0} if name == 'insert'
                                     else {'outputs': [2], 'singleton': None})
                    self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
                    index = next(f for f in plan['formals'] if f['name'] == 'index')
                    self.assertTrue(index['entry'] and index['ok'] and index['err'])
                    item = next(f for f in plan['formals'] if f['name'] == 'item')
                    self.assertEqual([item[k] for k in ('entry', 'ok', 'err')],
                                     [True,False,True] if name == 'insert' else [False,True,False])
                    with self.assertRaises(Diagnostic) as caught:
                        export(checked, name)
                    self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
