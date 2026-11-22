"""Whole pure scalar helpers compose with existing resource call boundaries."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/resources/independent-scalar-match'
CASES=json.loads((PACKET/'CASES.json').read_text())
FENCES=json.loads((PACKET/'ADDITIVE-FENCES.json').read_text())
ADOPTION=json.loads((PACKET/'ADOPTION.json').read_text())
CORRECTIONS=json.loads((PACKET/'FENCE-CORRECTIONS.json').read_text())


def fence_source(row,key):
    changes=[c for c in CORRECTIONS['rows'] if c['id']==row['id']]
    if not changes:return row[key]
    if len(changes)!=1:raise AssertionError('one exact named correction required')
    change=changes[0];source=row[key]
    if source.count(change['from'])!=change['occurrences_per_source']:
        raise AssertionError('frozen correction anchor differs')
    return source.replace(change['from'],change['to'])


class IndependentScalarMatch(unittest.TestCase):
    def core_admits(self,path):
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def provider(self,path,directory):
        self.core_admits(path)
        run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',path],capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider actual exit {run.returncode}\n{run.stdout}{run.stderr}')
        return Provider.for_source(path,json.loads(run.stdout)['interface'],output_directory=directory)

    def test_selected_public_API_and_actual_Core_both_call_modes(self):
        api=CASES['api_literal']
        expected=dict(api,fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest())
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/CASES['provider'],directory)
            for treatment,file in CASES['treatments'].items():
                with self.subTest(treatment=treatment):
                    checked=load(PACKET/file,library)
                    self.assertEqual(checked.api(CASES['api_entry']),expected)
                    for calls in ('inline','shared'):
                        core,mapping=export(checked,CASES['entry'],calls=calls)
                        self.assertTrue(mapping)
                        path=directory/(treatment+'-'+calls+'.vive');path.write_text(core);self.core_admits(path)

    def test_closed_numeric_instance_composes_with_the_ordinary_resource_caller(self):
        actor=json.loads((PACKET/'TEMPLATE-COMPOSITION.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/CASES['provider'],directory)
            checked=load(directory/'template.vive',library,source=actor['source'])
            instances=[f for f in checked.functions.values() if 'template_instance' in f]
            self.assertEqual(len(instances),actor['expected_instances'])
            self.assertEqual(instances[0]['template_instance']['argument'],actor['expected_instance_argument'])
            self.assertEqual(checked.api('run')['functions'],CASES['api_literal']['functions'])
            for mode in ('inline','shared'):
                core,mapping=export(checked,'run',calls=mode);self.assertTrue(mapping)
                path=directory/(mode+'.vive');path.write_text(core);self.core_admits(path)

    def test_each_profile_refusal_has_an_admitted_actual_provider_control(self):
        self.assertEqual(len(FENCES['rows']),10)
        self.assertEqual(hashlib.sha256((ROOT/CORRECTIONS['frozen_fixture']).read_bytes()).hexdigest(),CORRECTIONS['frozen_sha256'])
        self.assertEqual([r['id'] for r in CORRECTIONS['rows']],['unselected-external-provider'])
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);ordinary=self.provider(ROOT/CASES['provider'],directory)
            for row in FENCES['rows']:
                with self.subTest(case=row['id']):
                    library=ordinary
                    if row.get('providers'):
                        parts=[]
                        for ref in row['providers']:
                            data=(ROOT/ref['path']).read_bytes()
                            self.assertEqual(hashlib.sha256(data).hexdigest(),ref['sha256']);parts.append(data)
                        provider=directory/'combined.vive';provider.write_bytes(b'\n'.join(parts))
                        library=self.provider(provider,directory)
                    path=directory/(row['id']+'.vive')
                    load(path,library,source=fence_source(row,'control'))
                    if row['id'] in {'direct-live-owner-context','empty-site-in-owner-producing-function'}:
                        adoption=json.loads((ROOT/'surface/tests/resources/unchanged-scalar-match/ADOPTION.json').read_text())
                        changes={r['id']:r for r in adoption['rows']}
                        self.assertEqual(set(changes),{'direct-live-owner-context','empty-site-in-owner-producing-function'})
                        self.assertEqual(changes[row['id']]['historical_code'],row['expected_code'])
                        self.assertIsNone(changes[row['id']]['current_code'])
                        load(path,library,source=fence_source(row,'candidate'))
                    elif row['id'] in {'hidden-resource-callee','unselected-external-provider','unused-borrowed-owner-parameter'}:
                        load(path,library,source=fence_source(row,'candidate'))
                    else:
                        with self.assertRaises(Diagnostic) as caught:load(path,library,source=fence_source(row,'candidate'))
                        self.assertEqual(caught.exception.code,row['expected_code'])
                        self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_exact_historical_combined_graph_refusal_adopts_only_pure_helper(self):
        historical=ROOT/ADOPTION['historical_fixture']
        self.assertEqual(hashlib.sha256(historical.read_bytes()).hexdigest(),ADOPTION['historical_sha256'])
        self.assertEqual([r['id'] for r in ADOPTION['rows']],['resource-graph-and-owning-operations'])
        old=json.loads(historical.read_text())
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory)
            for change in ADOPTION['rows']:
                row=next(r for r in old['rows'] if r['id']==change['id'])
                self.assertEqual(row['expected_code'],change['historical_code'])
                self.assertIsNone(change['current_code'])
                library=self.provider(ROOT/row['provider'],directory)
                self.assertEqual(load(directory/'control.vive',library,source=fence_source(row,'control')).api('run'),
                                 load(directory/'candidate.vive',library,source=fence_source(row,'candidate')).api('run'))


if __name__=='__main__':unittest.main()
