#!/usr/bin/env python3
"""Inspect retained original division observations, with no compiler or target run."""
import argparse
import json
from pathlib import Path

SENTINEL=987654321


def require(condition,message):
    if not condition:raise ValueError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True)==json.dumps(expected,sort_keys=True),message)


def expected_reference(rows):
    return [dict(id=row['id'],ok=row['expected']['status']=='ok',
        words=[] if row['expected']['status']=='trap' else[int(row['expected']['value'])],
        fault=None,allocations=0,owners_created=0,owners_released=[],elements_held=0,byte_regions=[])
        for row in rows]


def review(directory,numeric_baseline,packet=Path(__file__).resolve().parent):
    cases=json.loads((packet/'CASES.json').read_text());math=cases['behaviors'];hosts=cases['host_composition']['rows']
    for rows,size in [(math,28),(hosts,6)]:
        require(len(rows)==len({r['id'] for r in rows})==size,'exact original row coverage')
    totals=dict.fromkeys(('math_reference','math_native','host_reference','host_safe','host_raw',
                         'native_clients','object_compiles'),0)
    for phase in ['baseline','candidate']:
        report=json.loads((directory/(phase+'-report.json')).read_text())
        require(report['phase']==phase and report['status']=='passed',phase+' status')
        require(report['head_start']==report['head_end'],phase+' guarded HEAD changed')
        specs=[('core_'+entry,[r for r in math if r['entry']==entry]) for entry in cases['entries']] if phase=='baseline' else [
            ('division_'+style+'_'+entry,[r for r in math if r['entry']==entry])
            for style in ['inline','shared'] for entry in cases['entries']]
        styles=['authored'] if phase=='baseline' else ['inline','shared']
        host_units={'host_'+style+'_'+entry:[r for r in hosts if r['entry']==entry]
                    for style in styles for entry in cases['host_composition']['entries']}
        expected_units=dict(specs);expected_units.update(host_units)
        require(len(report['units'])==len(expected_units),'exact unit count')
        require({u['id'] for u in report['units']}==set(expected_units),'exact original unit coverage')
        counts=dict.fromkeys(totals,0)
        for unit in report['units']:
            same(unit['reference']['actual'],expected_reference(expected_units[unit['id']]),unit['id']+' Reference')
        counts['math_reference']=sum(len(rows) for _,rows in specs)
        counts['host_reference']=sum(len(rows) for rows in host_units.values())
        expected_pure=[]
        for identity,rows in specs:
            for row in rows:
                ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
                expected_pure.append(dict(unit=identity,id=row['id'],ok=ok,value=value,
                                          physical_output=value if ok else SENTINEL))
        pure=[o for o in report['observations'] if o['cohort']=='pure']
        modes=[o['mode'] for o in pure]
        require(len(modes)==len(set(modes))==2 and set(modes)=={'O0','O3'},phase+' exact native profiles')
        for observation in pure:
            same(observation['actual'],expected_pure,phase+' pure native selected value/status/output activity')
        counts['math_native']=2*counts['math_reference']
        wanted={(unit,mode,row['id']):row for unit,rows in host_units.items() for mode in ['O0','O3'] for row in rows}
        seen=set()
        for observation in report['observations']:
            if observation['cohort']=='pure':continue
            require(observation['cohort']=='host','unknown native cohort')
            key=observation['unit'],observation['mode'],observation['id']
            require(key in wanted and key not in seen,'unexpected/duplicate host observation');seen.add(key)
            row=wanted[key];ok=row['expected']['status']=='ok';value=int(row['expected']['value']) if ok else None
            expected=dict(safe=dict(ok=ok,value=value),raw=dict(ok=ok,word=value if ok else 0),
                safe_trace=row['expected_trace'],raw_trace=row['expected_trace'],unchanged_projected_input=True)
            same(observation['actual'],expected,str(key)+' inline operand order/once/captured activity')
        require(seen==set(wanted),'missing host native observations')
        counts['host_safe']=counts['host_raw']=2*counts['host_reference']
        counts['native_clients']=2+2*len(host_units)
        counts['object_compiles']=2*len(specs)+2*len(host_units)
        same(report['counts'],counts,phase+' exact original cohort counts')
        for name,value in counts.items():totals[name]+=value
    for style in ['inline','shared']:
        for entry in ['add','product','difference']:
            identity='narrow_'+style+'_'+entry
            for name in ['generated.vive','api.json']:
                original=(numeric_baseline/('baseline-'+identity)/name).read_bytes()
                require((directory/('baseline-'+identity)/name).read_bytes()==original and
                        (directory/('candidate-'+identity)/name).read_bytes()==original,
                        'prior arithmetic Core/API byte compatibility')
    return dict(status='passed original division saved manual-row inspection',counts=totals,
        numeric_baseline=str(numeric_baseline),
        limits='Retained actuals only, no target replay; separate informed loop/CLI cohorts excluded. Raw Core JSON has no JS-safe claim.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('directory',type=Path)
    parser.add_argument('--numeric-baseline',type=Path,required=True)
    parser.add_argument('--packet',type=Path,default=Path(__file__).resolve().parent);args=parser.parse_args()
    print(json.dumps(review(args.directory,args.numeric_baseline,args.packet),indent=2))
