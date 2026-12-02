"""Known scalar match joins preserve payload scopes and reject broader authority."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, parse

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/scalar-match-value'
CASES=json.loads((PACKET/'CASES.json').read_text())
NEGATIVES=json.loads((PACKET/'NEGATIVES.json').read_text())['rows']
ADDITIVE=json.loads((PACKET/'ADDITIVE-FENCES.json').read_text())


def nodes(value):
    if isinstance(value,dict):
        if 'kind' in value:yield value
        for child in value.values():yield from nodes(child)
    elif isinstance(value,list):
        for child in value:yield from nodes(child)


class ScalarMatchValue(unittest.TestCase):
    def test_exact_public_API_and_actual_Core_both_call_modes(self):
        api=CASES['api_literal']
        fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        expected=dict(api,fingerprint=fingerprint)
        with tempfile.TemporaryDirectory() as directory:
            for treatment in CASES['treatments']:
                with self.subTest(treatment=treatment):
                    checked=load(PACKET/(treatment+'.vive'))
                    self.assertEqual(checked.api(),expected)
                    self.assertEqual(checked.functions['truth']['result'],'Bool')
                    # Bool has Source/API coverage only in this packet.
                    for mode in ('inline','shared'):
                        core,mapping=export(checked,'run',calls=mode)
                        self.assertTrue(mapping)
                        path=Path(directory)/(treatment+'-'+mode+'.vive');path.write_text(core)
                        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                                           capture_output=True,text=True,timeout=120)
                        self.assertEqual(run.returncode,0,
                                         f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def test_Positive_binding_has_one_match_value_and_no_authored_default(self):
        source=(PACKET/'candidate.vive').read_text();tree=parse(source)
        run=next(d for d in tree['declarations'] if d['name']['text']=='run')
        binding,terminal=run['body']['statements']
        self.assertEqual(binding['kind'],'bind')
        self.assertEqual(binding['name']['text'],'picked')
        self.assertEqual(binding['annotation']['text'],'Positive')
        value=binding['value']
        self.assertEqual(value['kind'],'matchValue')
        self.assertEqual(value['value']['kind'],'call')
        self.assertEqual(value['value']['name']['text'],'probe')
        self.assertEqual(sum(n['kind']=='call' and n['name']['text']=='probe' for n in nodes(binding)),1)
        self.assertEqual([a['tag']['text'] for a in value['arms']],['Ok','Err'])
        self.assertEqual([[n['text'] for n in a['names']] for a in value['arms']],[['value'],['error']])
        self.assertEqual(terminal['kind'],'ret')
        self.assertFalse(any(n['kind']=='assign' and n.get('name',{}).get('text')=='picked' for n in nodes(run)))
        # API bounds exclude zero; Core path occupancy is checked separately above.
        # The separate runtime gate observes the literal fallback2 and trap outputs;
        # no particular optimizer text is used as a default-initialization oracle.
        self.assertEqual(CASES['api_literal']['domains']['Positive'],[2,9])
        fallback=next(r for r in CASES['rows'] if r['id']=='fallback-positive-two')
        self.assertEqual(fallback['expected'],{'ok':True,'words':[2],'elements_held':0})
        for arm in value['arms']:
            self.assertEqual(arm['arrow']['text'],'=>')
            token=arm['arrow'];line=source.splitlines()[token['line']-1]
            self.assertEqual(line[token['column']-1:][:2],'=>')
            self.assertIn('value',arm)
        self.assertEqual(len({(a['arrow']['line'],a['arrow']['column']) for a in value['arms']}),2)

    def test_eight_frozen_semantic_and_syntax_refusals_keep_exact_codes(self):
        self.assertEqual(len(NEGATIVES),8)
        for row in NEGATIVES:
            expected='S_SYNTAX' if row['expected'].startswith('syntax') else row['expected'].split()[0]
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                load(PACKET/'negative.vive',source=row['source'])
            self.assertEqual(caught.exception.code,expected)
        # This includes exact same-bound nominals, exhaustive tags/arity,
        # unselected static constants and selected-arm payload scope escape.

    def test_additive_type_correct_controls_precede_each_boundary_refusal(self):
        interfaces={}
        with tempfile.TemporaryDirectory() as directory:
            directory=Path(directory)
            for row in ADDITIVE['rows']:
                if row['id']=='unanchored-literals':continue
                with self.subTest(case=row['id']):
                    library=None
                    if row.get('provider'):
                        provider=ROOT/row['provider']
                        self.assertEqual(hashlib.sha256(provider.read_bytes()).hexdigest(),row['provider_sha256'])
                        if provider not in interfaces:
                            run=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',provider],
                                               capture_output=True,text=True,timeout=120)
                            self.assertEqual(run.returncode,0,
                                             f'provider actual exit {run.returncode}\n{run.stdout}{run.stderr}')
                            interfaces[provider]=json.loads(run.stdout)['interface']
                        library=Provider.for_source(provider,interfaces[provider],output_directory=directory)
                    if row.get('origin'):
                        self.assertEqual(hashlib.sha256((ROOT/row['origin']).read_bytes()).hexdigest(),row['origin_sha256'])
                    path=directory/(row['id']+'.vive')
                    path.write_text(row['control'])
                    load(path,library) # No early type/protocol failure earns coverage.
                    path.write_text(row['candidate'])
                    if row['id']=='resource-graph-and-owning-operations':
                        # Exact additive admission; the frozen old row remains historical.
                        adoption=json.loads((ROOT/'surface/tests/resources/independent-scalar-match/ADOPTION.json').read_text())
                        self.assertEqual([r['id'] for r in adoption['rows']],[row['id']])
                        self.assertEqual(adoption['rows'][0]['historical_code'],row['expected_code'])
                        self.assertIsNone(adoption['rows'][0]['current_code'])
                        load(path,library)
                    elif row['id']=='copyable-Result-result':
                        adoption=json.loads((ROOT/'surface/tests/outcome-match-value/ADOPTION.json').read_text())
                        item=next(r for r in adoption['rows'] if r['id']==row['id'])
                        self.assertEqual(item['historical_code'],row['expected_code'])
                        self.assertIsNone(item['current_code'])
                        checked=load(path,library)
                        self.assertEqual(checked.api('run'),load(path,library,source=row['control']).api('run'))
                    elif row['id']=='copyable-record-result':
                        # New exact Source-only adoption; the old packet and its
                        # earlier refusal receipts remain immutable.
                        adoption=json.loads((ROOT/'surface/tests/record-match-value/ADOPTION.json').read_text())
                        self.assertEqual([r['id'] for r in adoption['rows']],[row['id']])
                        self.assertEqual(adoption['rows'][0]['historical_code'],row['expected_code'])
                        self.assertIsNone(adoption['rows'][0]['current_code'])
                        checked=load(path,library)
                        # Preserve the existing provider-free flat record ABI.
                        # The prospective Source-only label was too broad.
                        correction=json.loads((ROOT/'surface/tests/record-match-value/ADOPTION-CORRECTION.json').read_text())
                        self.assertEqual(correction['row'],row['id'])
                        self.assertEqual(checked.api('run'),load(path,source=row['control']).api('run'))
                        for mode in ('inline','shared'):
                            core,_=export(checked,'run',calls=mode)
                            emitted=directory/('record-adopted-'+mode+'.vive');emitted.write_text(core)
                            admitted=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',emitted],capture_output=True,text=True,timeout=120)
                            self.assertEqual(admitted.returncode,0,admitted.stdout+admitted.stderr)
                        provider=ROOT/correction['with_provider']['provider']
                        observed=subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',provider],capture_output=True,text=True,timeout=120)
                        self.assertEqual(observed.returncode,0,observed.stdout+observed.stderr)
                        attached=Provider.for_source(provider,json.loads(observed.stdout)['interface'],output_directory=directory)
                        bound=load(path,attached)
                        self.assertEqual(bound.api('run'), checked.api('run'))
                        export(bound, 'run')
                    elif row['id'] in {'readonly-byte-view', 'readonly-host-root', 'task-context'}:
                        load(path,library)
                    else:
                        with self.assertRaises(Diagnostic) as caught:load(path,library)
                        self.assertEqual(caught.exception.code,row['expected_code'])
                        self.assertNotEqual(caught.exception.code,'S_SYNTAX')

    def test_literal_arms_cannot_choose_the_missing_nominal_result_context(self):
        row=next(r for r in ADDITIVE['rows'] if r['id']=='unanchored-literals')
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'literal-context.vive'
            load(path,source=row['control'])
            with self.assertRaises(Diagnostic) as caught:load(path,source=row['candidate'])
            self.assertEqual(caught.exception.code,row['expected_code'])

    def test_returned_statement_and_explicit_return_arm_controls_are_unchanged(self):
        # Distinct S015 statement and S014 arm controls retain their old authority.
        for directory in ('returned-match','match-return-arms'):
            for file in ('control.vive','candidate.vive'):
                with self.subTest(profile=directory,file=file):
                    checked=load(ROOT/'surface/tests'/directory/file)
                    self.assertIn('run',checked.api()['functions'])


if __name__=='__main__':unittest.main()
