#!/usr/bin/env python3
"""Inspect retained full-word actuals against literal manual rows; run no targets."""
import argparse
import json
from pathlib import Path

SENTINEL=987654321


def require(condition,message):
    if not condition:raise ValueError(message)


def expected_reference(rows):
    return [dict(id=row['id'],ok=row['expected']['status']=='ok',
        words=[] if row['expected']['status']=='trap' else[int(row['expected']['value'])],
        fault=None,allocations=0,owners_created=0,owners_released=[],elements_held=0,byte_regions=[])
        for row in rows]


def review(directory,packet=Path(__file__).resolve().parent):
    cases=json.loads((packet/'CASES.json').read_text());narrow=json.loads((packet/'NARROW.json').read_text())
    math=cases['behaviors'];small=narrow['rows'];captured=cases['captured_cleanup']['rows']
    for rows,size in [(math,34),(small,6),(captured,4)]:
        require(len(rows)==len({r['id'] for r in rows})==size,'exact independent/informed row coverage')
    totals=dict.fromkeys(('math_reference','narrow_reference','math_native','narrow_native',
        'capture_reference','capture_safe','capture_raw','native_clients','object_compiles'),0)
    for phase in ['baseline','candidate']:
        report=json.loads((directory/(phase+'-report.json')).read_text())
        require(report['phase']==phase and report['status']=='passed',phase+' status')
        require(report['head_start']==report['head_end'],phase+' guarded HEAD changed')
        specs=[]
        if phase=='baseline':
            specs += [('core_'+entry,[r for r in math if r['entry']==entry],'math') for entry in cases['entries']]
            specs += [('narrow_'+style+'_'+entry,[r for r in small if r['entry']==entry],'narrow')
                      for style in ['inline','shared'] for entry in ['add','product','difference']]
        else:
            specs += [('word_'+style+'_'+entry,[r for r in math if r['entry']==entry],'math')
                      for style in ['inline','shared'] for entry in cases['entries']]
        capture_units=['capture_authored'] if phase=='baseline' else ['capture_inline','capture_shared']
        expected_units={identity:rows for identity,rows,_ in specs}
        expected_units.update({identity:captured for identity in capture_units})
        require(len(report['units'])==len(expected_units),'exact unit count')
        require({u['id'] for u in report['units']}==set(expected_units),'exact unit coverage')
        counts=dict.fromkeys(totals,0)
        for unit in report['units']:
            require(unit['reference']['actual']==expected_reference(expected_units[unit['id']]),unit['id']+' Reference')
        for _,rows,cohort in specs:counts[cohort+'_reference']+=len(rows)
        counts['capture_reference']=4*len(capture_units)
        expected_pure=[]
        for identity,rows,_ in specs:
            for row in rows:
                ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
                expected_pure.append(dict(unit=identity,id=row['id'],ok=ok,value=value,
                                          physical_output=value if ok else SENTINEL))
        pure=[o for o in report['observations'] if o['cohort']=='pure']
        keys=[(o['profile'],o['mode']) for o in pure]
        require(len(keys)==len(set(keys))==4 and set(keys)=={(p,m) for p in ['int128','portable'] for m in ['O0','O3']},phase+' exact native profiles')
        for observation in pure:
            require(observation['actual']==expected_pure,phase+' pure native value/status/output activity')
        for _,rows,cohort in specs:counts[cohort+'_native']+=4*len(rows)
        wanted={(unit,mode,row['id']):row for unit in capture_units for mode in ['O0','O3'] for row in captured}
        seen=set()
        for observation in report['observations']:
            if observation['cohort']=='pure':continue
            require(observation['cohort']=='capture','unknown native cohort')
            key=observation['unit'],observation['mode'],observation['id']
            require(key in wanted and key not in seen,'unexpected/duplicate capture observation');seen.add(key)
            row=wanted[key];ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
            expected=dict(safe=dict(ok=ok,value=value),raw=dict(ok=ok,word=value if ok else 0),
                safe_trace=row['expected_trace'],raw_trace=row['expected_trace'],unchanged_projected_input=True)
            require(observation['actual']==expected,str(key)+' captured values/traces/inactive carrier')
        require(seen==set(wanted),'missing capture native observations')
        counts['capture_safe']=counts['capture_raw']=8*len(capture_units)
        counts['native_clients']=4+2*len(capture_units)
        counts['object_compiles']=4*len(specs)+2*len(capture_units)
        require(report['counts']==counts,phase+' complete cohort counts')
        proofs=report['product_selection']
        require(len(proofs)==2 and {p['profile'] for p in proofs}=={'int128','portable'},'missing native product selection proof')
        for proof in proofs:
            portable=proof['profile']=='portable'
            require(proof.get('actual_preprocessor_confirmed') is True and proof['portable'] is portable,'missing native product selection proof')
            body=(directory/(phase+'-'+proof['profile']+'-preprocessed.c')).read_text()
            require(('const uint64_t al = (uint32_t)a' in body) is portable,'preprocessed portable product branch differs')
            require(('const __uint128_t full = ' in body) is (not portable),'preprocessed native product branch differs')
        product='core_product' if phase=='baseline' else 'word_inline_product'
        require('vv_word_product(' in (directory/('unit-'+product)/'unit.c').read_text(),'product helper not actually called')
        for name,value in counts.items():totals[name]+=value
    for style in ['inline','shared']:
        for entry in ['add','product','difference']:
            identity='narrow_'+style+'_'+entry
            for name in ['generated.vive','api.json']:
                require((directory/('baseline-'+identity)/name).read_bytes()==
                        (directory/('candidate-'+identity)/name).read_bytes(),'narrow Core/API byte compatibility')
    return dict(status='passed retained full-word manual-row inspection',counts=totals,
        limits='Saved evidence only; no fresh target/source/tool qualification or JS-safe claim for raw Core JSON.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('directory',type=Path)
    parser.add_argument('--packet',type=Path,default=Path(__file__).resolve().parent);args=parser.parse_args()
    print(json.dumps(review(args.directory,args.packet),indent=2))
