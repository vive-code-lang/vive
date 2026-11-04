#!/usr/bin/env python3
"""Frozen private outcome inference through actual Core and native execution."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3];CORE=ROOT/'core';TESTS=ROOT/'surface/tests'
sys.path[:0] = [str(ROOT), str(TESTS)]
from parameters.replay import DIMENSIONS, wanted
from propagation.transport import caller
from surface.tests.fixtures.sources import reverse_functions


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',passed=False,source_freeze_commit='c4eb1e2',generated_from_surface=True,
        observations=[],rejections=[],controls=[],promoted_sources=[],explicit_core_equal=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        tmp=args.report.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit {p.returncode}: {p.stderr[-1600:]}')
        return p
    def emit(label,source,entry,strategy):
        path=out/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
            '--calls',strategy,'--output',path,'--map',path.with_suffix('.map.json')])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,arity,width,flags):
        c=out/(label+'.c');adapter=out/(label+'-caller.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']).stdout)
        adapter.write_text(caller(arity,width))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,adapter,'-o',binary]);return binary
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
            compiler=run('cc',[cc,'--version']).stdout.splitlines()[0])
        cases=json.loads((TESTS/'parameters/cases.json').read_text())['cases']
        holdouts=json.loads((HERE/'cases.json').read_text())
        groups=[dict(id='parameters',source=HERE/'program.vive',dimensions=DIMENSIONS,cases=cases)]
        for case in holdouts['accepted']:
            for order,source in [('original',case['source']),('reversed',reverse_functions(case['source']))]:
                label=case['id']+'-'+order;path=out/(label+'.surface.vive');path.write_text(source)
                groups.append(dict(id=label,source=path,dimensions={case['entry']:(len(case['inputs']),len(case['expected']['words']))},cases=[case]))
        profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}
        for group in groups:
            for strategy in ('inline','shared'):
                for entry,(arity,width) in group['dimensions'].items():
                    selected=[c for c in group['cases'] if c['entry']==entry]
                    inputs=[','.join(map(str,c['inputs'])) or '-' for c in selected];expected=[wanted(c) for c in selected]
                    label=group['id']+'-'+strategy+'-'+entry
                    path=emit(label,group['source'],entry,strategy)
                    if group['id']=='parameters':
                        control=emit('explicit-'+strategy+'-'+entry,TESTS/'parameters/program.vive',entry,strategy)
                        assert path.read_text()==control.read_text(),label
                        report['explicit_core_equal'].append(dict(entry=entry,strategy=strategy))
                    observed=[json.loads(line) for line in run(label+'-ref',[lake,'env','lean','--run',TESTS/'results/Reference.lean',path,'surface_export',*inputs]).stdout.splitlines()]
                    assert observed==expected,(label,'reference',observed,expected)
                    row=dict(group=group['id'],strategy=strategy,entry=entry,
                        inputs=[c['inputs'] for c in selected],reference=observed,native={})
                    for profile,flags in profiles.items():
                        binary=native(label+'-'+profile,path,arity,width,flags)
                        observed=[json.loads(line) for line in run(label+'-'+profile,[binary,*inputs]).stdout.splitlines()]
                        assert observed==expected,(label,profile,observed,expected)
                        row['native'][profile]=observed
                    report['observations'].append(row);save()
        for case in holdouts['rejected']:
            path=out/(case['id']+'.refused.vive');path.write_text(case['source'])
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',path],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for case in json.loads((TESTS/'parameters/rejections.json').read_text())['cases']:
            path=out/(case['id']+'.historical.vive');path.write_text(case['source'])
            if case['id']=='unresolved-private-outcome':
                for strategy in ('inline','shared'):
                    emit('promoted-'+strategy,path,'run',strategy)
                report['promoted_sources'].append(dict(id=case['id'],previous='S_TYPE',current='Core-admitted',strategies=['inline','shared']))
            else:
                diagnostic=json.loads(run('historical-'+case['id'],[ROOT/'surface/vive','check',path],2).stderr)['diagnostic']
                assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
                report['rejections'].append(dict(id='historical-'+case['id'],diagnostic=diagnostic))
        path=out/'swap-arguments.vive';text=(out/'parameters-shared-combine.vive').read_text()
        match=re.search(r'call surface_fn_1 (\w+) (\w+) (\w+) (\w+) (\w+) (\w+) (\w+) ->',text);assert match
        a,b,c,d,*outputs=match.groups()
        path.write_text(text.replace(match[0],f'call surface_fn_1 {c} {d} {a} {b} {" ".join(outputs)} ->'))
        run('swap-check',[CORE/'.lake/build/bin/vive','check',path])
        binary=native('swap',path,3,3,['-O2'])
        observed=json.loads(run('swap-run',[binary,'3,1,2']).stdout)
        assert observed['ok'] and observed['words']==[3,2,1]
        report['controls'].append(dict(id='swap-outcome-arguments',admitted=True,detected=True,observed=observed))
        original=out/'parameters-inline-copy.vive';lines=original.read_text().splitlines()
        mapping=json.loads(original.with_suffix('.map.json').read_text())['mappings']
        helper_line=next(i for i,line in enumerate((HERE/'program.vive').read_text().splitlines(),1) if line.startswith('replace('))
        locations=[m['core_line']-1 for m in mapping if m['line']==helper_line];copies=[]
        for index in locations[:2]:
            match=re.fullmatch(r'\s*set (\w+) (\w+)',lines[index]);assert match
            local,snapshot=match.groups()
            earlier=next(re.fullmatch(r'\s*set '+snapshot+r' (\w+)',line) for line in reversed(lines[:index]) if re.fullmatch(r'\s*set '+snapshot+r' (\w+)',line))
            copies.append((local,earlier[1]))
        for index in locations:
            for local,actual in copies:lines[index]=re.sub(r'\b'+local+r'\b',actual,lines[index])
        path=out/'alias-parameter.vive';path.write_text('\n'.join(lines)+'\n')
        run('alias-check',[CORE/'.lake/build/bin/vive','check',path]);binary=native('alias',path,2,3,['-O2'])
        observed=json.loads(run('alias-run',[binary,'0,1']).stdout)
        assert observed['ok'] and observed['words']!=[2,3,0]
        report['controls'].append(dict(id='alias-private-parameter',admitted=True,detected=True,observed=observed))
        report.update(status='passed',passed=True,reference_count=sum(len(r['reference']) for r in report['observations']),
            native_count=sum(len(obs) for r in report['observations'] for obs in r['native'].values()),
            limits=['Exact private copyable inputs only; no public outcome ABI, owner inference or generics.',
                    'Finite independent observations and admitted mutations, not a native-refinement proof.'])
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1
    save();print(f"PASS: {report['reference_count']} reference / {report['native_count']} native");return 0


if __name__=='__main__':raise SystemExit(main())
