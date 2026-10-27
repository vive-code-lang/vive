#!/usr/bin/env python3
"""Replay a frozen uncertain-submission policy through actual Surface/Core/C."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'
PROVIDER=HERE/'provider.vive'
FIELDS=('begin_refused','begin_code','submit_unknown','submit_value','committed_on_submit',
        'poll_unknown','poll_value','release_refused','release_code','abort_refused','abort_code')
TAGS={'Confirmed':0,'Unknown':1,'Cleanup':2,'Both':3,'Open':4}


def reference_expected(case):
    e=case['expected'];words=[]
    if e['status']=='returned':
        tag=TAGS[e['variant']]
        words=[tag,e['primary'] if tag==3 else e['error'] if tag else e['value'],
               e['secondary'] if tag==3 else 0]
    return dict(inputs=case['inputs'],ok=e['status']=='returned',words=words,fault=None)


def model(case):
    """Encode configured provider answers, independently of literal expectations."""
    p=case['provider']
    bodies={
      'raw_begin':(f"set data {p['begin_code']}\n  return err" if p['begin_refused']
                   else 'set handle 41\n  set data 0\n  return ok'),
      'raw_submit':f"drop txn\n  set ticket 1041\n  set data {p['submit_value']}\n  return "+('err' if p['submit_unknown'] else 'ok'),
      'raw_poll':f"set data {p['poll_value']}\n  return "+('err' if p['poll_unknown'] else 'ok'),
      'raw_abort':f"drop handle\n  set data {p['abort_code'] if p['abort_refused'] else 0}\n  return "+('err' if p['abort_refused'] else 'ok'),
      'raw_release':f"drop handle\n  set data {p['release_code'] if p['release_refused'] else 0}\n  return "+('err' if p['release_refused'] else 'ok'),
    }
    def replace(m):
        name,signature=m.groups()
        return f'private proc {name} {signature}\n  {bodies.pop(name)}\nend'
    text=re.sub(r'^private foreign trusted nounwind proc (\w+) c \w+ (.*)$',replace,PROVIDER.read_text(),flags=re.M)
    assert not bodies
    return text


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    cases=json.loads((HERE/'cases.json').read_text())['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    source_path=HERE/'program.vive';source=source_path.read_text()
    report=dict(status='running',passed=False,freeze_commit='893aebb',generated_from_surface=True,
                reference=[],native={},rejections=[],controls=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        tmp=args.report.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit {p.returncode}: {p.stderr[-1800:]}')
        return p
    def emit(label,strategy,library=PROVIDER,directory=out,source=source_path):
        path=directory/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--core-library',library,
            '--lake',lake,'--entry','run','--calls',strategy,'--output',path])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,flags,observer=HERE/'observer.c'):
        c=out/(label+'.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,
            'surface_export','vive_ticket','--trust-foreign-module',PROVIDER]).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,observer,'-o',binary]);return binary
    def inputs(case):return [*case['inputs'],*(int(case['provider'][name]) for name in FIELDS)]
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
                      compiler=run('cc',[cc,'--version']).stdout.splitlines()[0])
        for case in refusals:
            assert source.count(case['replace'])==1
            path=out/(case['id']+'.surface.vive');path.write_text(source.replace(case['replace'],case['with_text']))
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',path,
                '--core-library',PROVIDER,'--lake',lake],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            path=emit(strategy,strategy)
            for grant in (None,source_path):
                label=strategy+('-ungranted' if grant is None else '-wrong-grant')
                command=[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_ticket']
                if grant:command+=['--trust-foreign-module',grant]
                denied=run(label,command,1)
                assert not denied.stdout and 'requires host trust' in denied.stderr
                report['rejections'].append(dict(id=label,stdout_empty=True))
            for case in cases:
                directory=out/(strategy+'-'+case['id']);directory.mkdir()
                library=directory/'provider.vive';library.write_text(model(case))
                generated=emit(strategy+'-'+case['id'],strategy,library,directory)
                observed=json.loads(run(strategy+'-'+case['id']+'-ref',[lake,'env','lean','--run',
                    ROOT/'surface/tests/results/Reference.lean',generated,'surface_export',','.join(map(str,case['inputs']))]).stdout)
                wanted=reference_expected(case)
                assert observed==wanted,(case['id'],observed,wanted)
                report['reference'].append(dict(strategy=strategy,id=case['id'],observed=observed))
            for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                label=strategy+'-'+profile;binary=native(label,path,flags);observations=[]
                for case in cases:
                    observed=json.loads(run(label+'-'+case['id'],[binary,*inputs(case)]).stdout)
                    assert observed==case['expected'],(case['id'],observed,case['expected'])
                    observations.append(dict(id=case['id'],observed=observed))
                report['native'][label]=observations;save()
        # A legal source edit loses uncertainty but retains exact cleanup/events.
        changed=out/'lost-uncertainty.surface.vive'
        changed.write_text(source.replace('Err(e) => { return Unknown(e); }','Err(e) => { return Confirmed(0); }'))
        path=emit('lost-uncertainty','shared',source=changed);binary=native('lost-uncertainty',path,['-O2'])
        case=next(c for c in cases if c['id']=='unknown-already-committed')
        observed=json.loads(run('lost-uncertainty-observe',[binary,*inputs(case)]).stdout)
        assert observed['variant']=='Confirmed' and observed!=case['expected']
        assert observed['events']==case['expected']['events'] and observed['committed']
        report['controls'].append(dict(id='discard-unknown-zero',admitted=True,detected=True,observed=observed))
        # A faulty provider may satisfy its custody signature but reset external state.
        changed=out/'rollback-observer.c'
        text=(HERE/'observer.c').read_text();needle='custody = 0; ++releases;';assert text.count(needle)==1
        changed.write_text(text.replace(needle,needle+' committed = false;'))
        binary=native('rollback-on-release',out/'shared.vive',['-O2'],changed)
        observed=json.loads(run('rollback-on-release-observe',[binary,*inputs(case)]).stdout)
        assert observed!=case['expected'] and not observed['committed']
        assert {k:v for k,v in observed.items() if k!='committed'}=={k:v for k,v in case['expected'].items() if k!='committed'}
        report['controls'].append(dict(id='release-resets-external-state',admitted=True,detected=True,observed=observed))
        report.update(status='passed',passed=True,case_count=len(cases),limitations=[
            'Controlled synchronous protocol provider; no real database/network recovery or crash durability.',
            'Core occupancy and Surface custody do not prove external completion or provider identity.',
            'Modeled Surface traps only; runtime faults, cancellation and general native correctness remain outside this check.',
            'Existing S-OWNER-002/004 composition; no new parser/Core capability or token-efficiency acceptance.'])
        save();print(f'PASS: {len(cases)*2} reference/{len(cases)*6} native observations, {len(refusals)} source refusals, four grants and two edit controls');return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
