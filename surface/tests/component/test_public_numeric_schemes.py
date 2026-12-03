"""Public numeric schemes defer dependent checks and preserve exact instance authority."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load, parse
from surface.tools import context

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/inference/public-numeric-schemes'
CASES=json.loads((PACKET/'CASES.json').read_text())
_spec=importlib.util.spec_from_file_location('public_numeric_sources',PACKET/'sources.py')
sources=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sources)


class PublicNumericSchemes(unittest.TestCase):
    @contextmanager
    def graph(self,treatment='candidate',root='main'):
        with tempfile.TemporaryDirectory() as directory:
            path=sources.materialize(directory,treatment=treatment,root=root)
            yield path,Path(directory)

    def core_admits(self,text,directory,label):
        path=directory/(label+'.core.vive');path.write_text(text)
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                           capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,
                         f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def refuses(self,path,code,source=None):
        with self.assertRaises(Diagnostic) as caught:load(path,source=source)
        self.assertEqual(caught.exception.code,code)
        self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_importing_lane_under_an_alias_keeps_the_intrinsic(self):
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            (directory / 'lane.vive').write_text('module lane; pub add[T](x:T,y:T)->T { return x; }')
            path = directory / 'caller.vive'
            path.write_text('module caller; import lane as other; '
                            'pub domain Word=0..18446744073709551615; '
                            'pub twice[T](x:T)->T { return lane.add(other.add(x,x),x,8); } '
                            'pub run(x:Word)->Word { return twice(x); }')
            checked = load(path)
            self.assertIn('lane.add', checked.observation['schemes'])
            core, _ = export(checked, 'run')
            self.core_admits(core, directory, 'run')

    def test_unused_library_reports_deferred_schemes_without_concrete_entries(self):
        with self.graph(root='numeric_library') as (path,_):
            checked=load(path);api=checked.api()
            self.assertEqual(api['functions'],{})
            self.assertEqual(api['schemes'],CASES['scheme_headers'])
            self.assertEqual(api['domains'],CASES['standalone_library_full_api_domains'])
            self.assertEqual(checked.functions,{})
            self.assertEqual(set(checked.observation['schemes']),set(CASES['scheme_headers']))
            for name,header in CASES['scheme_headers'].items():
                with self.subTest(scheme=name):
                    observed=checked.observation['schemes'][name]
                    for key,value in header.items():self.assertEqual(observed[key],value)
                    self.assertEqual(observed['checked_instances'],[])
                    selected=checked.api(name)
                    self.assertEqual(selected['functions'],{})
                    self.assertEqual(selected['schemes'],{name:header})
                    self.assertEqual(selected['domains'],CASES['selected_scheme_domain_closure'][name])
                    for mode in ('inline','shared'):
                        with self.assertRaises(Diagnostic) as caught:export(checked,name,calls=mode)
                        self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_two_clients_match_concrete_apis_and_both_actual_Core_call_modes(self):
        for root in ('client_a','client_b'):
            apis=[]
            for treatment in CASES['treatments']:
                with self.subTest(root=root,treatment=treatment),self.graph(treatment,root) as (path,directory):
                    checked=load(path);apis.append(checked.api())
                    entries=sorted({r['entry'] for r in CASES['rows'] if r['root']==root})
                    for entry in entries:
                        self.assertNotIn('template_instance',checked.functions[entry])
                        for mode in ('inline','shared'):
                            core,mapping=export(checked,entry,calls=mode)
                            self.assertTrue(mapping)
                            self.core_admits(core,directory,entry+'-'+mode)
            self.assertEqual(apis[0],apis[1])

    def test_combined_graph_keeps_six_exact_instances_and_all_alias_request_sites(self):
        with self.graph() as (path,_):
            checked=load(path)
            generated={n:r for n,r in checked.functions.items() if 'template_instance' in r}
            self.assertEqual(len(generated),CASES['combined_graph']['instances'])
            plans={}
            for name,row in generated.items():
                origin=row['template_instance'];declaration=origin['declaration'].rsplit('.',1)[-1]
                plans[declaration,origin['argument']]=(name,row)
            for declaration,key in [('maximum','maximum_arguments'),('choose','choose_arguments'),('adjust','adjust_arguments')]:
                self.assertEqual({argument for decl,argument in plans if decl==declaration},
                                 set(CASES['combined_graph'][key]))
            count=plans['maximum','client_a.Count'][1]['template_instance']
            self.assertEqual(len(count['requests']),CASES['combined_graph']['maximum_count_requests'])
            self.assertEqual(len({(r['source'],r['line'],r['column'],r['ordinal']) for r in count['requests']}),3)
            self.assertNotEqual(plans['maximum','client_a.Count'][0],plans['maximum','client_b.Twin'][0])
            self.assertNotEqual(plans['maximum','client_a.Count'][0],plans['maximum','client_b.Hidden'][0])
            for name,header in checked.observation['schemes'].items():
                declaration=name.rsplit('.',1)[-1]
                actual=sorted(n for (decl,_),(n,_) in plans.items() if decl==declaration)
                self.assertEqual(header['checked_instances'],actual)
            self.assertEqual(checked.observation['schemes']['numeric_library.deferred']['checked_instances'],[])

    def test_each_requested_instance_checks_literals_independent_of_call_order(self):
        byte=CASES['literal_admission']['byte_append']
        positive=CASES['literal_admission']['positive_append']
        with self.graph(root='client_a') as (path,_):
            original=path.read_text()
            self.assertEqual(load(path,source=original+byte).functions['deferred_byte']['result'],'client_a.Byte')
            for suffix in (byte+'\n'+positive,positive+'\n'+byte):
                with self.subTest(suffix=suffix):self.refuses(path,'S_CONSTANT',original+suffix)

    def test_frozen_unused_preflight_cases_validate_names_scopes_types_and_purity(self):
        with tempfile.TemporaryDirectory() as directory:
            for case in CASES['preflight_negative_codes']:
                with self.subTest(case=case):
                    path,code=sources.materialize_refusal(directory,case)
                    self.assertEqual(code,CASES['preflight_negative_codes'][case])
                    self.refuses(path,code)
            for case,source in sources.PREFLIGHT_POSITIVES.items():
                with self.subTest(positive=case):
                    checked=load(Path(directory)/'valid.vive',source=source)
                    self.assertEqual(checked.api()['functions'],{})
                    self.assertEqual(checked.observation['schemes']['deferred']['checked_instances'],[])

    def test_mixed_nominals_and_private_imports_do_not_gain_scheme_authority(self):
        with self.graph() as (path,directory):
            original=path.read_text()
            mixed=original.replace('module main;','module main; import numeric_library as lib;',1)
            mixed+='pub conflict(x:a.Count,y:b.Twin)->a.Count { return lib.maximum(x,y); }'
            self.refuses(path,'S_TYPE',mixed)
            library=directory/'numeric_library.vive'
            library.write_text(library.read_text().replace('pub deferred[T]','deferred[T]',1))
            client=directory/'client_a.vive'
            client.write_text(client.read_text()+CASES['extra_import_refusal']['client_a_append'])
            self.refuses(client,CASES['extra_import_refusal']['expected_code'])

    def test_unused_external_reachability_requires_an_admitted_provider_prerequisite(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);provider=directory/'provider.vive'
            adoption=json.loads((PACKET/'PROVIDER-ADOPTION.json').read_text())
            core=(PACKET/adoption['core']).read_text()
            provider.write_text(core)
            self.core_admits(core,directory,'provider')
            run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',provider],
                               capture_output=True,text=True,timeout=120)
            self.assertEqual(run.returncode,0,f'provider declaration actual exit {run.returncode}\n{run.stderr}')
            library=Provider.for_source(provider,json.loads(run.stdout)['interface'],output_directory=directory)
            control=(PACKET/adoption['source_control']).read_text()
            # Actual old-tool Core+Source prerequisites admitted independently.
            check(control,library)
            prefix=control[:control.index('pub run(')]
            source=prefix+adoption['unused_public_scheme']
            with self.assertRaises(Diagnostic) as caught:check(source,library)
            self.assertEqual(caught.exception.code,CASES['provider_preflight']['expected_source_code'])

    def test_context_retains_one_authored_body_for_public_scheme_and_its_instances(self):
        with self.graph(root='numeric_library') as (path,_):
            checked=load(path)
            for name in CASES['scheme_headers']:
                with self.subTest(scheme=name):
                    details=context.describe(checked,name,dependencies=True)
                    row=details['templates'][name]
                    self.assertTrue(row['public'])
                    self.assertEqual(row['checking'],'per-closed-instance')
                    self.assertEqual(row['instances'],[])
                    parsed=parse(path.read_text(),path=path)
                    decl=next(d for d in parsed['declarations'] if d['name']['text']==name)
                    self.assertIn(name+'[T]',row['header'])
                    self.assertTrue(row['body'].startswith('{'))
                    self.assertEqual(decl['type_parameters'][0]['text'],'T')
                    self.assertEqual(sum(r.get('body')==row['body'] for r in details['functions'].values()),0)
        with self.graph() as (path,_):
            checked=load(path);details=context.describe(checked,'run',
                expand=('client_a.run_byte','client_b.run_twin','client_b.run_hidden'),dependencies=True)
            row=details['templates']['numeric_library.maximum']
            self.assertEqual(len(row['instances']),4)
            for name in row['instances']:
                self.assertEqual(details['functions'][name]['body'],
                                 'generated closed instance; authored body in templates.numeric_library.maximum')

    def test_historical_public_boundary_refusal_has_explicit_additive_adoption(self):
        adoption=json.loads((PACKET/'ADOPTION.json').read_text())
        old=json.loads((ROOT/adoption['historical']['cases']).read_text())
        row=next(r for r in old['isolated_negative_snippets'] if r['id']=='public-template')
        self.assertEqual(row['source'],adoption['historical']['source'])
        checked=load(PACKET/'historical-adoption.vive',source=row['source'])
        self.assertIn('max',checked.api()['schemes'])
        self.assertEqual(len(checked.observation['schemes']['max']['checked_instances']),1)
        for source in adoption['additional_parse_adoptions']:
            self.assertTrue(parse(source)['declarations'][-1]['public'])


if __name__=='__main__':unittest.main()
