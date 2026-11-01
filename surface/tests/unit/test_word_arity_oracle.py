"""Independent numeric outcome contract and frozen literal witnesses."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

CORPUS=Path(__file__).resolve().parents[1]/'libraries/multi-output/arities/cases.json'


def validate(data):
    assert data['status']=='frozen-before-arity-receiver-implementation'
    assert data['admission']=='normal-closed'
    seen=set();total=0
    for family in data['families']:
        good,bad=family['ok_fields'],family['err_fields']
        assert good in range(4) and bad in range(4)
        layout=family['layout'];assert layout in ('separate','shared')
        if layout=='shared':assert good>0 and bad>0
        order=tuple(family['order']);assert order in (('Err','Ok'),('Ok','Err'))
        key=good,bad,layout,order;assert key not in seen;seen.add(key)
        assert family['width']==1+max(good,bad)
        cases=set()
        for case in family['cases']:
            seed,mode,corrupt=case['inputs'];entry=case['entry']
            assert entry in ('run','ignore')
            key=entry,seed,mode,corrupt;assert key not in cases;cases.add(key)
            count=good if mode==1 else bad
            traps=seed not in (0,1) or mode not in (0,1) or corrupt not in range(4) or 1<=corrupt<=count
            assert case.get('trap',False) is traps
            if traps:assert 'words' not in case
            else:
                payload=[(0 if mode else 30)+10*i+9*seed for i in range(count)]
                expected=[order.index('Ok' if mode else 'Err'),*payload,*([0]*(max(good,bad)-count))]
                assert case['words']==(expected if entry=='run' else [seed])
        for entry in ('run','ignore'):
            for mode,count in ((0,bad),(1,good)):
                for seed in (0,1):assert (entry,seed,mode,0) in cases
                for corrupt in range(1,count+1):assert (entry,0,mode,corrupt) in cases
                if count<3:assert (entry,1,mode,count+1) in cases
            for seed,mode,corrupt in ((2,1,0),(0,2,0),(0,1,4),(2**64-1,0,0)):
                assert (entry,seed,mode,corrupt) in cases
        total+=len(cases)
    assert seen=={(a,b,layout,order) for a in range(4) for b in range(4)
        for layout in ('separate','shared') if layout=='separate' or min(a,b)>0
        for order in (('Err','Ok'),('Ok','Err'))}
    assert total==1280


class WordArityOracle(unittest.TestCase):
    def test_frozen_matrix_covers_all_pairs_layouts_tags_guards_and_consumers(self):
        validate(json.loads(CORPUS.read_text()))

    def test_independent_witnesses_distinguish_tag_order_padding_and_empty_exits(self):
        data=json.loads(CORPUS.read_text())
        def words(family,identifier):
            f=next(f for f in data['families'] if f['id']==family)
            return next(c['words'] for c in f['cases'] if c['id']==identifier)
        self.assertEqual(words('ok0-err0-separate-err-first','run-mode0-seed0'),[0])
        self.assertEqual(words('ok0-err0-separate-err-first','run-mode1-seed0'),[1])
        self.assertEqual(words('ok3-err1-shared-err-first','run-mode0-seed0'),[0,30,0,0])
        self.assertEqual(words('ok3-err1-shared-err-first','run-mode1-seed1'),[1,9,19,29])
        self.assertEqual(words('ok1-err3-shared-ok-first','run-mode0-seed1'),[1,39,49,59])
        self.assertEqual(words('ok1-err3-shared-ok-first','ignore-mode0-seed1'),[1])
        self.assertEqual(words('ok1-err3-shared-ok-first','ignore-mode0-seed0'),[0])

    def test_missing_families_guards_and_changed_literal_answers_are_detected(self):
        raw=json.loads(CORPUS.read_text())
        for defect in ('family','guard','tag','padding','ignored-guard'):
            data=deepcopy(raw)
            if defect=='family':data['families'].pop()
            elif defect=='guard':data['families'][-1]['cases'].pop()
            elif defect=='tag':data['families'][0]['cases'][0]['words']=[1]
            elif defect=='padding':
                f=next(f for f in data['families'] if f['id']=='ok3-err0-separate-err-first')
                f['cases'][0]['words']=[0,1,0,0]
            else:
                f=data['families'][-1]
                c=next(c for c in f['cases'] if c['entry']=='ignore' and c.get('trap'))
                c.pop('trap');c['words']=[1]
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                validate(data)

    def test_frozen_mutant_answers_use_existing_literals_and_are_distinct(self):
        families={f['id']:f for f in json.loads(CORPUS.read_text())['families']}
        data=json.loads(CORPUS.with_name('mutants.json').read_text())
        self.assertEqual(data['planned_programs'],36)
        self.assertEqual(data['planned_reference_observations'],36)
        self.assertEqual(data['planned_native_observations'],108)
        self.assertEqual(len({m['id'] for m in data['mutants']}),6)
        for mutant in data['mutants']:
            family=families[mutant['family']]
            case=next(c for c in family['cases'] if c['id']==mutant['case'])
            intended=dict(inputs=case['inputs'],ok=not case.get('trap',False),words=case.get('words',[]),fault=None)
            self.assertEqual(mutant['intended'],intended)
            self.assertNotEqual(mutant['mutated'],intended)
            self.assertEqual(mutant['mutated']['inputs'],intended['inputs'])


if __name__=='__main__':unittest.main()
