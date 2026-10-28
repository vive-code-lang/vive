"""Selection preserves checked facts without manufacturing authority."""
from contextlib import redirect_stdout, redirect_stderr
from copy import deepcopy
import io
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from surface.compiler.cli import main
from surface.compiler.core_interface import select_declarations

ROOT = Path(__file__).resolve().parents[2]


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

    def test_transitive_cycles_and_unknown_metadata_survive(self):
        query = deepcopy(self.public)
        ticket = next(n for n in query['nominals'] if n['name']=='Ticket')
        secret = next(n for n in query['nominals'] if n['name']=='Secret')
        ticket['future_dependency'] = {'kind':'nominal','name':'Secret','arguments':[]}
        secret['future_dependency'] = {'kind':'nominal','name':'Ticket','arguments':[]}
        query['future_envelope'] = {'detail':[3,1,None], 'type':{'kind':'nominal','name':'Secret'}}
        proc = next(p for p in query['procedures'] if p['name']=='try_consume')
        proc['future_contract'] = {'fault':'unspecified'}
        proc['formals'][0]['future_position'] = None
        snapshot = deepcopy(query)
        result = select_declarations(query,['try_consume'])
        self.assertEqual(result['nominals'],query['nominals'])
        self.assertEqual(result['future_envelope'],query['future_envelope'])
        self.assertEqual(result['procedures'],[proc])
        self.assertEqual(query,snapshot)
        result['procedures'][0]['formals'][0]['entry'] = False
        self.assertEqual(query,snapshot)
        # A retained envelope reference matters even for a scalar-only selection.
        self.assertEqual(select_declarations(query,['client'])['nominals'],query['nominals'])

    def test_missing_ambiguous_or_malformed_facts_fail_closed(self):
        for mutation in ('missing','duplicate-type','duplicate-procedure','bad-reference'):
            query=deepcopy(self.public)
            if mutation=='missing': query['nominals']=[]
            elif mutation=='duplicate-type': query['nominals'].append(query['nominals'][0])
            elif mutation=='duplicate-procedure': query['procedures'].append(query['procedures'][0])
            else: query['future']={'kind':'nominal','name':False}
            with self.subTest(mutation=mutation),self.assertRaises(ValueError):
                select_declarations(query,['try_consume'])
        for names in ([], [''], ['client','client'], ['helper'], 'client', [False]):
            with self.subTest(names=names),self.assertRaises(ValueError):
                select_declarations(self.public,names)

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
        with patch('surface.compiler.core_interface.query',side_effect=[self.public,changed,RuntimeError('refresh failed')]) as query:
            first=self.invoke(args); second=self.invoke(args); failed=self.invoke(args)
            self.assertEqual(first[0],0); self.assertEqual(second[0],0)
            self.assertTrue(json.loads(first[1])['procedures'][0]['formals'][0]['err'])
            self.assertFalse(json.loads(second[1])['procedures'][0]['formals'][0]['err'])
            self.assertEqual(failed[:2],(3,'')); self.assertIn('refresh failed',failed[2])
            self.assertEqual(query.call_count,3)
            self.assertTrue(all(c.kwargs['engine']=='compiled' for c in query.call_args_list))

    def test_default_and_lexical_routes_keep_the_existing_query(self):
        with patch('surface.compiler.core_interface.query',return_value=self.public) as query:
            code,out,err=self.invoke(['core-api','ignored.vive'])
            self.assertEqual((code,err),(0,'')); self.assertEqual(json.loads(out),self.public)
            query.assert_called_once()
        with patch('surface.compiler.core_interface.query',return_value=self.lexical) as query:
            code,out,err=self.invoke(['core-api','ignored.vive','--within','--select','helper'])
            self.assertEqual((code,err),(0,'')); self.assertEqual(json.loads(out)['nominals'],[])
            self.assertTrue(query.call_args.kwargs['within'])
        with patch('surface.compiler.core_interface.query') as query:
            for command in ('check','api','emit-core','emit-core-export','emit-core-unit','run','build'):
                code,out,err=self.invoke([command,'ignored.vive','--select','client'])
                self.assertEqual((code,out),(3,'')); self.assertIn('--select requires core-api',err)
            query.assert_not_called()


if __name__=='__main__': unittest.main()
