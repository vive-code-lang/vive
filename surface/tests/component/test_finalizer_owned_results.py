"""Designated cleanup is terminal; explicit owner-producing operations remain legal."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/resources/finalizer-owned-results'
CASES = json.loads((PACKET/'CASES.json').read_text())
MESSAGE = 'resource finalizer must consume its owner without returning an owned value on either exit'


class FinalizerOwnedResults(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', PACKET/'provider.vive'],
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)
        cls.interface = json.loads(result.stdout)['interface']

    @contextmanager
    def checked(self, row):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)
            provider_path = graph/'provider.vive'
            provider_path.write_bytes((PACKET/CASES['provider']).read_bytes())
            provider = Provider.for_source(provider_path, self.interface, output_directory=graph)
            source = (PACKET/row['source']).read_text()
            entry = graph/'source.vive'
            entry.write_text(source)
            yield load(entry, provider, source=source), graph

    def assert_api(self, checked):
        expected = CASES['api_literal']
        wire = json.dumps(expected, sort_keys=True, separators=(',', ':')).encode()
        self.assertEqual(checked.api('run'), dict(expected, fingerprint=hashlib.sha256(wire).hexdigest()))

    def core_admits(self, checked, graph):
        for mode in CASES['call_modes']:
            with self.subTest(mode=mode):
                core, mappings = export(checked, CASES['entry'], calls=mode)
                self.assertTrue(mappings)
                path = graph/(mode+'.vive')
                path.write_text(core)
                result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', path],
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0,
                    'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_designated_owned_results_refuse_on_each_exit_at_using(self):
        rows = [row for row in CASES['cases'] if row['id'] in ('owner-on-ok','owner-on-error')]
        self.assertEqual({row['linear_arm'] for row in rows}, {'Ok','Err'})
        for row in rows:
            source = (PACKET/row['source']).read_text()
            lines = source.splitlines()
            line = next(i for i,text in enumerate(lines,1) if text=='resource R using bad_fin;')
            column = lines[line-1].index('bad_fin')+1
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(row):
                    pass
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertEqual(caught.exception.message, MESSAGE)
            self.assertEqual((caught.exception.token.line,caught.exception.token.column), (line,column))

    def test_explicit_repack_preserves_exact_transfer_and_core_admission(self):
        row = next(row for row in CASES['cases'] if row['id']=='ordinary-repack')
        with self.checked(row) as (checked, graph):
            self.assert_api(checked)
            self.assertEqual(checked.observation['owner_types']['R'], 'R')
            self.assertEqual(checked.functions['repack']['result'], {'Result':['R','Code']})
            self.assertEqual(checked.functions['repack']['access'], {'owner':'take'})
            plan = checked.observation['providers']['repack']
            self.assertEqual(plan['callee'], 'repack_ok')
            self.assertIsNone(plan['stored'])
            self.assertEqual([{key:f[key] for key in ('name','type','entry','ok','err')}
                              for f in plan['formals']], [
                {'name':'owner','type':'R','entry':True,'ok':False,'err':False},
                {'name':'next','type':'R','entry':False,'ok':True,'err':False},
                {'name':'code','type':'word','entry':False,'ok':False,'err':True}])
            self.assertEqual(context.describe(checked,'run',dependencies=True)
                             ['resources']['R']['trap_finalizer'], 'good_stop')
            self.core_admits(checked, graph)

    def test_copyable_nonzero_cleanup_payload_preserves_api_and_core(self):
        row = next(row for row in CASES['cases'] if row['id']=='copyable-nonzero-payload')
        with self.checked(row) as (checked, graph):
            self.assert_api(checked)
            self.assertEqual(checked.observation['owner_types']['R'], 'R')
            self.assertEqual(checked.functions['cleanup']['result'], {'Result':['Payload','Code']})
            self.assertEqual(checked.functions['cleanup']['access'], {'owner':'take'})
            plan = checked.observation['providers']['cleanup']
            self.assertEqual(plan['callee'], 'payload_stop')
            self.assertIsNone(plan['stored'])
            self.assertEqual([(f['type'],f['entry'],f['ok'],f['err']) for f in plan['formals']],
                             [('R',True,False,False),('word',False,True,True)])
            self.assertEqual(context.describe(checked,'run',dependencies=True)
                             ['resources']['R']['trap_finalizer'], 'cleanup')
            # The frozen provider returns literal5; API/Core checks do not claim
            # runtime publication, so keep the separate future Reference oracle.
            self.core_admits(checked, graph)


if __name__ == '__main__':
    unittest.main()
