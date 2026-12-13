"""Selection preserves checked facts without manufacturing authority."""
from contextlib import redirect_stdout, redirect_stderr
from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.tools.cli import main
from surface.tools.core_declarations import select_declarations

ROOT = Path(__file__).resolve().parents[3]


class DeclarationSelection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((ROOT/'surface/tests/interfaces/selection.json').read_text())
        record = json.loads((ROOT/'docs/spec/results/surface-query.json').read_text())
        def retained(kind):
            # The old evidence stores the observed ordered formals and nominal
            # declarations separately. This is unit input, not a fresh query.
            row=next(r for r in record['observations'] if r['id']==kind)
            return dict(procedures=[dict(name=n,formals=row['formals'][n])
                                   for n in row['procedure_order']],nominals=row['nominals'])
        cls.public = retained('public-client')
        cls.lexical = retained('lexical-provider')

    def test_frozen_names_order_and_opaque_nominals(self):
        for case in self.cases['positive']:
            interface = self.lexical if case.get('within') else self.public
            result = select_declarations(interface, case['select'])
            with self.subTest(case=case['id']):
                self.assertEqual([p['name'] for p in result['procedures']],case['procedures'])
                self.assertEqual([n['name'] for n in result['nominals']],case['nominals'])
                for row in result['procedures']:
                    self.assertEqual(row,next(p for p in interface['procedures'] if p['name']==row['name']))
                for row in result['nominals']:
                    self.assertEqual(row,next(n for n in interface['nominals'] if n['name']==row['name']))
                    self.assertEqual(bool(row['fields']),bool(case.get('within')))

    def test_operation_scopes_keep_frozen_exit_duties(self):
        cases=json.loads((ROOT/'surface/authoring/operations/context-cases.json').read_text())
        record=json.loads((ROOT/'docs/spec/results/surface-operation-continuation-probe.json').read_text())
        query=json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-body-query'))
        for case in cases['cases']:
            result=select_declarations(query,case['operations'])
            self.assertEqual([p['name'] for p in result['procedures']],case['operations'])
            self.assertEqual([n['name'] for n in result['nominals']],case['nominals'])
            for proc in result['procedures']:
                for edge,names in case['roles'].get(proc['name'],{}).items():
                    self.assertEqual([f['name'] for f in proc['formals'] if f[edge]],names)

    def invoke(self,args):
        out,err=io.StringIO(),io.StringIO()
        with redirect_stdout(out),redirect_stderr(err): code=main(args)
        return code,out.getvalue(),err.getvalue()

    def test_cli_freshness_and_failure_do_not_reuse_selected_facts(self):
        changed=deepcopy(self.public)
        proc=next(p for p in changed['procedures'] if p['name']=='try_consume')
        proc['formals'][0]['err']=False
        args=['core-api','ignored.vive','--select','try_consume','--core-query','compiled']
        with patch('surface.tools.core_interface.query',side_effect=[self.public,changed,RuntimeError('refresh failed')]) as query:
            first=self.invoke(args); second=self.invoke(args); failed=self.invoke(args)
            self.assertEqual(first[0],0); self.assertEqual(second[0],0)
            self.assertTrue(json.loads(first[1])['procedures'][0]['formals'][0]['err'])
            self.assertFalse(json.loads(second[1])['procedures'][0]['formals'][0]['err'])
            self.assertEqual(failed[:2],(3,'')); self.assertIn('refresh failed',failed[2])
            self.assertEqual(query.call_count,3)
            self.assertTrue(all(c.kwargs['engine']=='compiled' for c in query.call_args_list))

    def test_frontend_exposes_private_declarations_only_inside_the_provider(self):
        source = str(ROOT / 'surface/tests/interfaces/provider.vive')
        with patch.dict('os.environ', LAKE=''):
            code, out, err = self.invoke(['core-api', source])
            self.assertEqual((code, err), (0, ''))
            self.assertNotIn('helper', [p['name'] for p in json.loads(out)['procedures']])
            code, out, err = self.invoke(['core-api', source, '--within', '--select', 'helper'])
            self.assertEqual((code, err), (0, ''))
            self.assertEqual([p['name'] for p in json.loads(out)['procedures']], ['helper'])

    def test_library_queries_resolve_against_the_callers_project(self):
        with tempfile.TemporaryDirectory() as project, patch.dict('os.environ', LAKE=''):
            def query(name, entry):
                data = subprocess.check_output([ROOT/'vive', 'core-api', name, '--select', entry], cwd=project)
                self.assertEqual([p['name'] for p in json.loads(data)['procedures']], [entry])

            query('std.search', 'lower_bound')
            query('std/search.vive', 'lower_bound')
            missing = subprocess.run([ROOT/'vive', 'core-api', './std/search.vive'],
                                     cwd=project, capture_output=True)
            self.assertNotEqual(missing.returncode, 0)
            local = Path(project)/'std/search.vive'
            local.parent.mkdir()
            local.write_text('pub fn mine():word => 1\n')
            query('std.search', 'lower_bound')
            query('std/search.vive', 'mine')

    def test_selection_requires_core_api(self):
        with patch('surface.tools.core_interface.query') as query:
            for command in ('check','api','emit-core','emit-core-export','emit-core-unit','run','build'):
                code,out,err=self.invoke([command,'ignored.vive','--select','client'])
                self.assertEqual((code,out),(3,'')); self.assertIn('--select requires core-api',err)
            query.assert_not_called()


if __name__=='__main__': unittest.main()
