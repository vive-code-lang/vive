"""Returned-match syntax normalizes to existing statement/return authority."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.component.test_match_return_arms import meaning
from surface.tests.native import Diagnostic, check, export, parse

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/returned-match'
CASES=json.loads((PACKET/'CASES.json').read_text())
ORIGINS=json.loads((PACKET/'ORIGINS.json').read_text())
NEGATIVES=json.loads((PACKET/'NEGATIVES.json').read_text())['rows']
ADOPTION=json.loads((PACKET/'ADOPTION.json').read_text())
CANDIDATE=(PACKET/'candidate.vive').read_text()
CONTROL=(PACKET/'control.vive').read_text()


def nodes(value):
    if isinstance(value,dict):
        if 'kind' in value:yield value
        for child in value.values():yield from nodes(child)
    elif isinstance(value,list):
        for child in value:yield from nodes(child)


class ReturnedMatch(unittest.TestCase):
    def test_exact_api_and_both_checked_Core_call_modes(self):
        api=CASES['api_literal']
        fingerprint=hashlib.sha256(json.dumps(api,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        expected=dict(api,fingerprint=fingerprint)
        with tempfile.TemporaryDirectory() as directory:
            for treatment,source in [('control',CONTROL),('candidate',CANDIDATE)]:
                with self.subTest(treatment=treatment):
                    checked=check(source)
                    self.assertEqual(checked.api(),expected)
                    for mode in ('inline','shared'):
                        core,mapping=export(checked,'run',calls=mode)
                        self.assertTrue(mapping)
                        path=Path(directory)/(treatment+'-'+mode+'.vive');path.write_text(core)
                        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                                           capture_output=True,text=True,timeout=120)
                        self.assertEqual(run.returncode,0,
                                         f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def test_one_scrutinee_and_existing_match_and_ret_nodes(self):
        candidate=parse(CANDIDATE);control=parse(CONTROL)
        self.assertEqual(meaning(candidate),meaning(control))
        fn=candidate['declarations'][-1]
        match,=fn['body']['statements']
        self.assertEqual(match['kind'],'match')
        self.assertEqual(match['value']['kind'],'call')
        self.assertEqual(match['value']['name']['text'],'choose')
        self.assertEqual(sum(n['kind']=='call' and n['name']['text']=='choose' for n in nodes(fn)),
                         CASES['structural_expectations']['scrutinee_occurrences'])
        self.assertEqual(len(match['arms']),CASES['structural_expectations']['arms'])
        for arm in match['arms']:
            terminal,=arm['body']
            self.assertEqual(terminal['kind'],'ret')
            self.assertIsNotNone(terminal['value'])
            self.assertFalse(any(n['kind']=='match' for n in nodes(terminal['value'])))

    def test_outer_return_head_and_distinct_authored_arrow_return_sites(self):
        match=parse(CANDIDATE)['declarations'][-1]['body']['statements'][0]
        marker=ORIGINS['shared_return_marker']
        self.assertEqual(match['site'],{k:marker[k] for k in ('line','column')})
        lines=CANDIDATE.splitlines()
        for token in [marker,ORIGINS['match_token']]:
            self.assertEqual(lines[token['line']-1][token['column']-1:][:len(token['text'])],token['text'])
        sites=[]
        for arm,origin in zip(match['arms'],ORIGINS['arms'],strict=True):
            self.assertEqual(arm['tag']['text'],origin['tag'])
            terminal,=arm['body'];arrow=origin['arrow']
            expected={k:arrow[k] for k in ('line','column')}
            self.assertEqual(terminal['site'],expected)
            self.assertEqual(lines[arrow['line']-1][arrow['column']-1:][:2],'=>')
            sites.append((arrow['line'],arrow['column']))
            # Parenthesized expression-start and binary-operator root sites differ.
            # All expression nodes must remain at their own authored positions.
            start=origin['expression_start']
            for expr in nodes(terminal['value']):
                site=expr['site']
                self.assertGreaterEqual((site['line'],site['column']),(start['line'],start['column']))
        self.assertEqual(len(set(sites)),2)
        self.assertNotIn((marker['line'],marker['column']),sites)

    def test_twelve_frozen_negatives_use_only_explicit_scalar_value_adoptions(self):
        self.assertEqual(len(NEGATIVES),12)
        adopted={row['id']:row for row in ADOPTION['rows']}
        self.assertEqual(set(adopted),{'binding-expression','parenthesized-expression'})
        self.assertEqual(len(adopted),len(ADOPTION['rows']))
        for row in NEGATIVES:
            adoption=adopted.get(row['id'])
            if adoption:
                self.assertEqual(row['expected_code'],adoption['historical_code'])
                if adoption['current_code'] is None:continue
            expected=adoption['current_code'] if adoption else row['expected_code']
            with self.subTest(case=row['id']),self.assertRaises(Diagnostic) as caught:
                check(row['source'])
            self.assertEqual(caught.exception.code,expected)

    def test_adopted_parenthesized_and_completed_binding_values_admit(self):
        frozen={row['id']:row for row in NEGATIVES}
        for row in ADOPTION['rows']:
            source=row.get('completed_source',frozen[row['id']]['source'])
            with self.subTest(case=row['id']):
                checked=check(source)
                self.assertIn('run',checked.api()['functions'])
                tree=parse(source)
                self.assertEqual(sum(n['kind']=='matchValue' for n in nodes(tree)),1)
                for mode in ('inline','shared'):
                    core,mapping=export(checked,'run',calls=mode)
                    self.assertTrue(mapping)
                    with tempfile.TemporaryDirectory() as directory:
                        path=Path(directory)/'adopted.vive';path.write_text(core)
                        run=subprocess.run([ROOT/'core/.lake/build/bin/vive','check',path],
                                           capture_output=True,text=True,timeout=120)
                        self.assertEqual(run.returncode,0,
                                         f'actual Core exit {run.returncode}\n{run.stdout}{run.stderr}')

    def test_existing_explicit_return_arms_and_bare_expression_fences_stay_unchanged(self):
        source='module m; domain N=0..9; sum R { V(N), E } f(r:R)->N { BODY }'
        ordinary='match r { V(n) => return n; E => { return 0; } }'
        fn=parse(source.replace('BODY',ordinary))['declarations'][-1]
        arms=fn['body']['statements'][0]['arms']
        self.assertEqual([a['body'][0]['kind'] for a in arms],['ret','ret'])
        refused=parse(source.replace('BODY','match r { V(n) => return; E => return 0; }'))
        self.assertIsNone(refused['declarations'][-1]['body']['statements'][0]['arms'][0]['body'][0]['value'])
        for body in ['match r { V(n) => n; E => 0; }',
                     'return match r { V(n) => return n; E => 0; };']:
            with self.subTest(body=body),self.assertRaises(Diagnostic) as caught:parse(source.replace('BODY',body))
            self.assertEqual(caught.exception.code,'S_SYNTAX')

    def test_existing_block_expression_and_spawn_depth_budgets_remain_charged(self):
        for levels,spawn,admit in [(30,False,True),(31,False,False),(29,True,True),(30,True,False)]:
            value='spawn g { return n; }' if spawn else 'n'
            for returned in (False,True):
                branch=('return match r { V(n) => '+value+'; E => 0; };') if returned else (
                    'match r { V(n) => return '+value+'; E => return 0; }')
                source=('module m; domain N=0..1; sum R { V(N), E } f(r:R)->N { '
                        +'if true { '*levels+branch+' }'*levels+' }')
                with self.subTest(levels=levels,spawn=spawn,returned=returned):
                    if admit:parse(source)
                    else:
                        with self.assertRaises(Diagnostic) as caught:parse(source)
                        self.assertEqual(caught.exception.code,'S_LIMIT')
        for depth,admit in [(48,True),(49,False)]:
            value='('*depth+'n'+')'*depth
            source=('module m; domain N=0..1; sum R { V(N), E } f(r:R)->N { '
                    +'return match r { V(n) => '+value+'; E => 0; }; }')
            with self.subTest(expression_depth=depth):
                if admit:parse(source)
                else:
                    with self.assertRaises(Diagnostic) as caught:parse(source)
                    self.assertEqual(caught.exception.code,'S_LIMIT')


if __name__=='__main__':unittest.main()
