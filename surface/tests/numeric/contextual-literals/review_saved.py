#!/usr/bin/env python3
"""Inspect ten post-model regressions; never classify pre-fix defects as passes."""
import argparse
import hashlib
import json
from pathlib import Path

SENTINEL=987654321
DEFECT_VALUES={'A1':0,'A10':9,'AL1':0,'P2':0,'P4':0,'PL2':0}


def require(condition,message):
    if not condition:raise ValueError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True)==json.dumps(expected,sort_keys=True),message)


def reference(row,historical_defect=False):
    wrong=historical_defect and row['id'] in DEFECT_VALUES
    ok=wrong or row['expected']['status']=='ok'
    value=DEFECT_VALUES[row['id']] if wrong else row['expected'].get('value')
    return dict(id=row['id'],ok=ok,words=[value] if ok else[],fault=None,
        allocations=0,owners_created=0,owners_released=[],elements_held=0,byte_regions=[])


def review(directory,numeric_baseline,packet=Path(__file__).resolve().parent):
    rows=json.loads((packet/'CASES.json').read_text())['cases']
    require(len(rows)==len({r['id'] for r in rows})==10,'exact informed ten-case cohort')
    entries=['add','add_left','product','product_left'];results={};builds=dict(native_clients=0,object_compiles=0)
    for phase in ['baseline','candidate']:
        report=json.loads((directory/(phase+'-report.json')).read_text())
        expected_status='baseline-defect-recorded' if phase=='baseline' else 'passed'
        require(report['phase']==phase and report['status']==expected_status,'pre-fix negative classification / fixed status')
        require(report['head_start']==report['head_end'],phase+' guarded HEAD')
        specs=[('control','authored',entry) for entry in entries] if phase=='baseline' else[]
        specs += [('source',style,entry) for style in ['inline','shared'] for entry in entries]
        expected_units={kind+'_'+style+'_'+entry:(kind,style,entry) for kind,style,entry in specs}
        require(len(report['units'])==len(expected_units) and {u['id'] for u in report['units']}==set(expected_units),'exact unit coverage')
        counts=dict(control_reference=0,source_reference=0,control_native=0,source_native=0,
                    source_reference_mismatches=0,source_native_mismatches=0,
                    object_compiles=2*len(specs),native_clients=2)
        expected_native=[];manual_native=[];wanted_bad=[]
        for unit in report['units']:
            kind,style,entry=expected_units[unit['id']]
            require((unit['kind'],unit['style'],unit['entry'])==(kind,style,entry),'unit metadata')
            selected=[r for r in rows if r['entry']==entry]
            negative=phase=='baseline' and kind=='source'
            actual_expected=[reference(r,negative) for r in selected]
            same(unit['reference']['actual'],actual_expected,unit['id']+' historical/correct Reference values')
            bad=[r['id'] for r in selected if negative and r['id'] in DEFECT_VALUES]
            same(unit['reference']['mismatch_ids'],bad,'recorded defects must agree with manual oracle')
            counts[kind+'_reference']+=len(selected);counts['source_reference_mismatches']+=len(bad)
            if kind=='source':
                expected_api={'profile':'scalar-0','module':'contextual_literals','domains':{'Small':[0,10]},
                    'functions':{entry:{'parameters':[['n','Small']],'result':'Small'}}}
                expected_api['fingerprint']=hashlib.sha256(json.dumps(expected_api,sort_keys=True,separators=(',',':')).encode()).hexdigest()
                captures=[c for c in report['commands'] if c['label']==unit['id']+'-api']
                require(len(captures)==1 and captures[0]['returncode']==0,'selected API capture')
                same(json.loads(captures[0]['stdout']),expected_api,'Small public API changed')
        # Producer combines units in the frozen order, independent of report array order.
        for kind,style,entry in specs:
            identity=kind+'_'+style+'_'+entry;negative=phase=='baseline' and kind=='source'
            for row in [r for r in rows if r['entry']==entry]:
                actual=reference(row,negative);manual=reference(row)
                def native(value):
                    payload=value['words'][0] if value['ok'] else None
                    return dict(unit=identity,id=row['id'],ok=value['ok'],value=payload,
                                physical_output=payload if value['ok'] else SENTINEL)
                expected_native.append(native(actual));manual_native.append(native(manual))
                if negative and row['id'] in DEFECT_VALUES:wanted_bad.append([identity,row['id']])
        observations=report['observations'];modes=[o['mode'] for o in observations]
        require(len(modes)==len(set(modes))==2 and set(modes)=={'O0','O3'},'exact native modes')
        for observation in observations:
            same(observation['actual'],expected_native,phase+' fixed/historical native value and output activity')
            same(observation['expected_manual'],manual_native,'manual truth must not be rewritten to wrapped outputs')
            same(observation['mismatch_ids'],wanted_bad,'negative native defect classification')
        for kind,style,entry in specs:
            counts[kind+'_native']+=2*sum(r['entry']==entry for r in rows)
        counts['source_native_mismatches']=2*len(wanted_bad)
        same(report['counts'],counts,'complete separate cohort counts')
        results[phase]=counts
        for name in builds:builds[name]+=counts[name]
    for style in ['inline','shared']:
        for entry in ['add','product','difference']:
            identity='narrow_'+style+'_'+entry
            for name in ['generated.vive','api.json']:
                original=(numeric_baseline/('baseline-'+identity)/name).read_bytes()
                require((directory/('baseline-'+identity)/name).read_bytes()==original and
                        (directory/('candidate-'+identity)/name).read_bytes()==original,'fitting-constant Core/API compatibility')
    # Preserve both authored pre-fix Source and fixed generated bytes, not only summaries.
    for style in ['inline','shared']:
        for entry in entries:
            identity='source_'+style+'_'+entry
            before=(directory/identity/'generated.vive').read_bytes()
            after=(directory/('candidate-'+identity)/'generated.vive').read_bytes()
            require(bool(before) and bool(after) and before!=after,'pre-fix/fixed Source Core bytes must remain distinct')
    return dict(status='passed saved contextual-literal regression inspection',
        authored_core_positive=dict(reference=results['baseline']['control_reference'],native=results['baseline']['control_native']),
        pre_fix_source_NEGATIVE=dict(reference_recorded=results['baseline']['source_reference'],native_recorded=results['baseline']['source_native'],
            reference_mismatches=results['baseline']['source_reference_mismatches'],native_mismatches=results['baseline']['source_native_mismatches']),
        fixed_source_positive=dict(reference=results['candidate']['source_reference'],native=results['candidate']['source_native']),
        builds=builds,limits='Retained informed-ten evidence only. Pre-fix Source failures are never aggregated into conformance; no target replay.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('directory',type=Path)
    parser.add_argument('--numeric-baseline',type=Path,required=True)
    parser.add_argument('--packet',type=Path,default=Path(__file__).resolve().parent);args=parser.parse_args()
    print(json.dumps(review(args.directory,args.numeric_baseline,args.packet),indent=2))
