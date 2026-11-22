"""Site-pure scalar matches retain the original zero/one cohort and named list adoption."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/resources/unchanged-scalar-match'
COHORTS=[json.loads((PACKET/name).read_text()) for name in ('CASES.json','AFTER-SETTLEMENT-CASES.json')]
FENCES=json.loads((PACKET/'ADDITIVE-FENCES.json').read_text())
ADOPTION=json.loads((PACKET/'ADOPTION.json').read_text())
LIST_ADOPTION=json.loads((ROOT/'surface/tests/resources/ordinary-duty-matches/ADOPTION.json').read_text())
SCOPED_ADOPTION=json.loads((ROOT/'surface/tests/resources/scoped-duty-matches/ADOPTION.json').read_text())


class UnchangedScalarMatch(unittest.TestCase):
    def core_admits(self,path):
        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def provider(self,path,directory):
        self.core_admits(path)
        run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',path],capture_output=True,text=True,timeout=120)
        self.assertEqual(run.returncode,0,f'provider actual exit {run.returncode}\n{run.stdout}{run.stderr}')
        return Provider.for_source(path,json.loads(run.stdout)['interface'],output_directory=directory)

    def checked_Core(self,checked,directory,label):
        for mode in ('inline','shared'):
            core,mapping=export(checked,'run',calls=mode);self.assertTrue(mapping)
            path=directory/(label+'-'+mode+'.vive');path.write_text(core);self.core_admits(path)

    def test_both_frozen_cohorts_preserve_selected_API_and_actual_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/COHORTS[0]['provider'],directory)
            for ordinal,cohort in enumerate(COHORTS):
                api=cohort['api_literal']
                expected=dict(api,fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest())
                for treatment,file in cohort['treatments'].items():
                    with self.subTest(cohort=ordinal,treatment=treatment):
                        checked=load(PACKET/file,library)
                        self.assertEqual(checked.api(cohort['api_entry']),expected)
                        self.checked_Core(checked,directory,str(ordinal)+'-'+treatment)

    def test_ten_fences_each_have_an_admitted_control(self):
        self.assertEqual(len(FENCES['rows']),10)
        self.assertEqual(LIST_ADOPTION['historical_fixture'],str((PACKET/'ADDITIVE-FENCES.json').relative_to(ROOT)))
        self.assertEqual(hashlib.sha256((PACKET/'ADDITIVE-FENCES.json').read_bytes()).hexdigest(),LIST_ADOPTION['historical_sha256'])
        self.assertEqual([r['id'] for r in LIST_ADOPTION['rows']],['two-live-ordinary-duties'])
        self.assertEqual(SCOPED_ADOPTION['historical_sha256'],LIST_ADOPTION['historical_sha256'])
        self.assertEqual([r['id'] for r in SCOPED_ADOPTION['rows']],['scoped-live-policy'])
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);ordinary=self.provider(ROOT/COHORTS[0]['provider'],directory)
            for row in FENCES['rows']:
                with self.subTest(case=row['id']):
                    library=ordinary
                    if row.get('origin'):
                        ref=row['origin'];self.assertEqual(hashlib.sha256((ROOT/ref['path']).read_bytes()).hexdigest(),ref['sha256'])
                    if row.get('providers'):
                        parts=[]
                        for ref in row['providers']:
                            data=(ROOT/ref['path']).read_bytes()
                            self.assertEqual(hashlib.sha256(data).hexdigest(),ref['sha256']);parts.append(data)
                        provider=directory/(row['id']+'-provider.vive');provider.write_bytes(b'\n'.join(parts))
                        library=self.provider(provider,directory)
                    path=directory/(row['id']+'.vive')
                    load(path,library,source=row['control'])
                    if row['id'] in ('two-live-ordinary-duties','scoped-live-policy'):
                        adoption=(LIST_ADOPTION if row['id']=='two-live-ordinary-duties' else SCOPED_ADOPTION)['rows'][0]
                        self.assertEqual(adoption['historical_code'],row['expected_code'])
                        self.assertEqual(adoption['expected'],'admit')
                        self.assertIsNone(adoption['current_code'])
                        checked=load(path,library,source=row['candidate'])
                        self.checked_Core(checked,directory,'adopted-'+row['id'])
                        continue
                    if row['id'] in {'hidden-external-provider','hidden-resource-callee','owner-reference-through-borrow'}:
                        load(path,library,source=row['candidate'])
                        continue
                    with self.assertRaises(Diagnostic) as caught:load(path,library,source=row['candidate'])
                    loses_owner = row['id'] in {'private-pending-role-boundary','propagation-in-expression'}
                    self.assertEqual(caught.exception.code,'S_RESOURCE' if loses_owner else row['expected_code'])
                    self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_scalar_payload_shadows_live_owner_only_inside_its_arm(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/COHORTS[0]['provider'],directory)
            checked=load(directory/'shadow.vive',library,source=FENCES['shadow_positive'])
            self.assertEqual(checked.api('run')['functions'],COHORTS[0]['api_literal']['functions'])
            self.checked_Core(checked,directory,'shadow')

    def test_every_sequential_and_nested_site_is_certified(self):
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/COHORTS[0]['provider'],directory)
            for label in ('multiple_positive','nested_positive'):
                with self.subTest(case=label):
                    checked=load(directory/(label+'.vive'),library,source=FENCES[label])
                    self.checked_Core(checked,directory,label)

    def test_exact_two_historical_refusals_are_adopted_without_rewriting_bytes(self):
        historical=ROOT/ADOPTION['historical_fixture']
        self.assertEqual(hashlib.sha256(historical.read_bytes()).hexdigest(),ADOPTION['historical_sha256'])
        self.assertEqual({r['id'] for r in ADOPTION['rows']},{'direct-live-owner-context','empty-site-in-owner-producing-function'})
        self.assertEqual(len(ADOPTION['rows']),2)
        frozen=json.loads(historical.read_text())['rows']
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory);library=self.provider(ROOT/COHORTS[0]['provider'],directory)
            for adoption in ADOPTION['rows']:
                row=next(r for r in frozen if r['id']==adoption['id'])
                self.assertEqual(row['expected_code'],adoption['historical_code'])
                self.assertIsNone(adoption['current_code'])
                checked=load(directory/'adopted.vive',library,source=row['candidate'])
                control=load(directory/'control.vive',library,source=row['control'])
                self.assertEqual(checked.api('run'),control.api('run'))
                self.checked_Core(checked,directory,adoption['id'])


if __name__=='__main__':unittest.main()
