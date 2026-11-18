"""Numeric schemes retain nominal/purity boundaries around scalar Result matches."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/numeric-template-matches'
CASES=json.loads((PACKET/'CASES.json').read_text())
NEGATIVES=json.loads((PACKET/'NEGATIVES.json').read_text())['rows']
FENCES=json.loads((PACKET/'ADDITIVE-FENCES.json').read_text())


def clone_source(assignments):
    lines=['module result_clone_budget;','pub domain Flag=0..1;',
           'decide(flag:Flag)->Result[Flag,Flag] { if flag==0 { return Ok(flag); } return Err(flag); }',
           'pick[T](a:T,flag:Flag)->T {','x:T := a;',
           'x = match decide(flag) { Ok(value) => a; Err(error) => a; };',
           'x = T(x);']
    lines+=['x = x;']*assignments
    lines+=['return x;','}']
    for i in range(16):
        lines+=[f'pub domain N{i}=0..9;',
                f'pub run{i}(a:N{i})->N{i} {{ return pick(a,Flag(0)); }}']
    return '\n'.join(lines)+'\n'


class NumericTemplateMatches(unittest.TestCase):
    def core_admits(self,text,directory,label):
        path=directory/(label+'.vive');path.write_text(text)
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,
                         f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def test_exact_API_two_distinct_nominal_instances_and_both_Core_call_modes(self):
        api=CASES['api_literal']
        expected=dict(api,fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory)
            for treatment,file in CASES['treatments'].items():
                with self.subTest(treatment=treatment):
                    checked=load(PACKET/file)
                    self.assertEqual(checked.api(),expected)
                    instances={n:f for n,f in checked.functions.items() if 'template_instance' in f}
                    if treatment=='candidate':
                        self.assertEqual(len(instances),2)
                        self.assertEqual({f['template_instance']['argument'] for f in instances.values()},{'Value','Twin'})
                        self.assertEqual({f['template_instance']['declaration'] for f in instances.values()},{'pick'})
                    else:self.assertEqual(instances,{})
                    for entry in api['functions']:
                        for calls in ('inline','shared'):
                            core,mapping=export(checked,entry,calls=calls)
                            self.assertTrue(mapping)
                            self.core_admits(core,directory,treatment+'-'+entry+'-'+calls)

    def test_five_frozen_instance_refusals_keep_exact_categories(self):
        self.assertEqual(len(NEGATIVES),5)
        for row in NEGATIVES:
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                load(PACKET/'negative.vive',source=row['source'])
            self.assertEqual(caught.exception.code,row['expected_code'])
            self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_public_zero_instance_result_match_remains_deferred(self):
        checked=load(PACKET/'unused.vive',source=FENCES['public_positive'])
        self.assertEqual(checked.api()['functions'],{})
        self.assertEqual(set(checked.observation['schemes']),{'pick'})
        self.assertEqual(checked.observation['schemes']['pick']['checked_instances'],[])
        self.assertEqual(checked.api()['schemes']['pick']['checking'],'per-closed-instance')

    def test_every_additive_refusal_has_an_admitted_control(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory)
            for row in FENCES['rows']:
                with self.subTest(case=row['id']):
                    library=None
                    if row.get('provider'):
                        provider=ROOT/row['provider']
                        self.assertEqual(hashlib.sha256(provider.read_bytes()).hexdigest(),row['provider_sha256'])
                        self.core_admits(provider.read_text(),directory,'provider')
                        run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',provider],
                                           capture_output=True,text=True,timeout=120)
                        self.assertEqual(run.returncode,0,f'provider actual exit {run.returncode}\n{run.stdout}{run.stderr}')
                        library=Provider.for_source(provider,json.loads(run.stdout)['interface'],output_directory=directory)
                    path=directory/(row['id']+'.vive')
                    load(path,library,source=row['control'])
                    with self.assertRaises(Diagnostic) as caught:load(path,library,source=row['candidate'])
                    self.assertEqual(caught.exception.code,row['expected_code'])
                    self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_all_match_arms_and_payload_nodes_count_towards_cloned_syntax(self):
        # Independent accounting per closed instance: header3 +bind2 +match
        # assignment10 (scrutinee2,match1,two*(arm1+payload1+value1),stmt1)
        # +conversion assignment3 +502*ordinary assignment2 +return2 =1024.
        # Sixteen exact nominal instances total16384. One extra assignment
        # gives16416. Omitting either arm's nodes wrongly admits that actor.
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'budget.vive'
            checked=load(path,source=clone_source(502))
            self.assertEqual(sum('template_instance' in f for f in checked.functions.values()),16)
            with self.assertRaises(Diagnostic) as caught:load(path,source=clone_source(503))
            self.assertEqual(caught.exception.code,'S_LIMIT')
            self.assertEqual(caught.exception.message,'numeric template cloned syntax exceeds 16384 nodes')


if __name__=='__main__':unittest.main()
