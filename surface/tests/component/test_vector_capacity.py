"""Capacity observes the existing checked immutable resource-view contract."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core/std/vector_transfer.vive'
LIBRARY = ROOT/'surface/std/vector.vive'


class VectorCapacity(unittest.TestCase):
    provider = previous.UnchangedScalarMatch.provider
    core_admits = previous.UnchangedScalarMatch.core_admits

    def test_actual_checked_Core_capacity_signature_matches_len_contract(self):
        signatures = []
        for name in ('vector_len<word>', 'vector_capacity<word>'):
            run = subprocess.run([ROOT/'surface/vive', 'signature', CORE, '--entry', name],
                                 capture_output=True, text=True, timeout=120)
            self.assertEqual(run.returncode, 0,
                             f'actual signature exit {run.returncode}\n{run.stdout}{run.stderr}')
            row, = json.loads(run.stdout)['signatures']
            self.assertEqual(row['name'], name)
            self.assertTrue(row['public'])
            self.assertEqual(row['type_params'], [])
            self.assertEqual(row['parameters'],
                             [{'type': 'ref<Vector<word>>', 'name': 'vec', 'mode': 'read'}])
            self.assertEqual(row['success'], [{'type': 'word', 'name': 'size'}])
            self.assertEqual(row['failure'], [])
            self.assertEqual(row['frame'],
                             {'entry': ['vec:ref<Vector<word>>', 'size?:word'],
                              'ok': ['vec:ref<Vector<word>>', 'size:word'],
                              'err': ['vec:ref<Vector<word>>']})
            signatures.append(row)
        self.assertEqual(signatures[0]['parameters'], signatures[1]['parameters'])
        self.assertEqual(signatures[0]['frame'], signatures[1]['frame'])

    def test_public_capacity_and_len_keep_view_API_and_exact_adapter(self):
        with tempfile.TemporaryDirectory() as temporary:
            provider = self.provider(CORE, Path(temporary))
            checked = load(LIBRARY, provider)
            api = checked.api()
            for name in ('len', 'capacity'):
                fn = api['functions'][name]
                self.assertEqual(fn['parameters'], [['vec', 'std.vector.Vector']])
                self.assertEqual(fn['access'], {'vec': 'view'})
                self.assertEqual(fn['result'],
                                 {'Result': ['std.vector.Count', 'std.vector.Refused']})
                self.assertTrue(fn['surface_only'])
                plan, = [p for p in checked.observation['providers'].values()
                         if p['callee'] == 'vector_'+name+'<word>']
                self.assertEqual(plan['inputs'], [0])
                self.assertEqual(plan['ownerViews'], [0])
                self.assertEqual(plan['ok'], {'outputs': [1], 'singleton': None})
                self.assertEqual(plan['err'], {'outputs': [], 'singleton': 0})
                self.assertEqual(plan['formals'][0]['ty'],
                                 {'kind': 'ref', 'element': {'kind': 'buffer',
                                                          'element': {'kind': 'word'}}})
                with self.assertRaises(Diagnostic) as caught:
                    export(checked, name)
                self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
