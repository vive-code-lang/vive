#!/usr/bin/env python3
"""Frozen retained-owner loops through actual Core and an independent real file."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]; CORE=ROOT/'core'; PROVIDER=HERE/'provider.vive'
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
TAGS={'Ok':0,'Read':1,'Cleanup':2,'Both':3,'Open':4}


def expected_reference(case):
    e=case['expected']; words=[]
    if e['status']=='returned':
        tag=TAGS[e['variant']]
        words=[tag,e['primary'] if tag==3 else e['error'] if tag else e['value'],
               e['secondary'] if tag==3 else 0]
    return dict(inputs=case['inputs'],ok=e['status']=='returned',words=words,fault=None)


def model(case):
    """The opaque reference word is a read position, not the native file ID."""
    p=case['provider']; read=['add handle handle 1']
    for i in range(1,4):
        read += [f'eq handle {i} else next_{i}']
        if p['read_error_at']==i:
            read += [f"set data {p['read_code']}",'return err']
        elif i<=len(p['bytes']):
            read += [f"set data {p['bytes'][i-1]}",'return ok']
        else: read += ['set data 0','return err']
        read += [f'next_{i}:']
    read += ['set data 0','return err']
    bodies={
      'raw_open':f"set data {p['open_code']}\n  return err" if p['open_refused'] else 'set handle 0\n  set data 0\n  return ok',
      'raw_read':'\n  '.join(read),
      'raw_close':f"drop handle\n  set data {p['close_code'] if p['close_refused'] else 0}\n  return "+('err' if p['close_refused'] else 'ok'),
    }
    def replace(m):
        name,signature=m.groups();return f'private proc {name} {signature}\n  {bodies.pop(name)}\nend'
    text=re.sub(r'^private foreign trusted nounwind proc (\w+) c \w+ (.*)$',replace,PROVIDER.read_text(),flags=re.M)
    assert not bodies;return text


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--temporary-outputs',action='store_true',help='qualify the opt-in emitter through unchanged literal histories')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--require-clean-source',action='store_true')
    parser.add_argument('--lazy-locals',action='store_true')
    args=parser.parse_args()
    if args.lazy_locals:args.temporary_outputs=True
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH'],
         'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'}
    cases=json.loads((HERE/'cases.json').read_text())['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    source_path=HERE/'program.vive';source=source_path.read_text()
    report=dict(status='running',passed=False,freeze_commit='bc8d751',generated_from_surface=True,
                reference=[],native={},rejections=[],controls=[])
    if args.temporary_outputs:
        report['storage_compiler_revision'] = LAST_PYTHON
        report['experimental_emission']='lazy-scalar-v1' if args.lazy_locals else 'temporary-words-v1'
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        tmp=args.report.with_suffix('.tmp');tmp.write_text(json.dumps(report,indent=2)+'\n');tmp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit {p.returncode}: {p.stderr[-1800:]}')
        return p
    def emit(label,strategy,entry,library=PROVIDER,directory=out,source=source_path):
        path=directory/(label+'.vive')
        if args.temporary_outputs:
            interface=directory/(label+'.interface.json')
            interface.write_text(run(label+'-declarations',[CORE/'.lake/build/bin/declarations',library]).stdout)
            result=json.loads(run(label+'-surface',[sys.executable,ROOT/'surface/tests/temporary-words/emit.py',
                source,'--provider',library,'--interface',interface,'--entry',entry,
                '--calls',strategy,'--output',path,*(['--lazy-locals'] if args.lazy_locals else [])]).stdout)
            assert result['status']=='experimental-emission' and result['temporary_outputs']
        else:
            run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--core-library',library,
                '--lake',lake,'--entry',entry,'--calls',strategy,'--output',path])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,flags):
        c=out/(label+'.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,
            'surface_export','vive_loop','--trust-foreign-module',PROVIDER]).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE/'observer.c','-o',binary]);return binary
    def inputs(case):
        p=case['provider'];data=p['bytes']
        return [*case['inputs'],*(int(p[k]) for k in ('open_refused','open_code','read_error_at','read_code','close_refused','close_code')),len(data),*(data+[0]*(3-len(data)))]
    def source_state():
        def git(*args):
            return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
        clean=subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode
        assert clean in (0,1), 'cannot inspect tracked source state'
        return dict(commit=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),tracked_clean=clean==0)
    save()
    try:
        report['source_state_start']=source_state()
        report['require_clean_source']=args.require_clean_source
        if args.require_clean_source:
            assert report['source_state_start']['tracked_clean'], 'committed replay requires clean tracked source'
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
            for entry in ('run','early'):
                prefix=strategy+'-'+entry;path=emit(prefix,strategy,entry)
                for grant in (None,source_path):
                    label=prefix+('-ungranted' if grant is None else '-wrong-grant')
                    command=[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_loop']
                    if grant:command+=['--trust-foreign-module',grant]
                    denied=run(label,command,1)
                    assert not denied.stdout and 'requires host trust' in denied.stderr
                    report['rejections'].append(dict(id=label,stdout_empty=True))
                selected=[c for c in cases if c['entry']==entry]
                for case in selected:
                    label=strategy+'-'+case['id'];directory=out/label;directory.mkdir()
                    library=directory/'provider.vive';library.write_text(model(case))
                    generated=emit(label,strategy,entry,library,directory)
                    observed=json.loads(run(label+'-ref',[lake,'env','lean','--run',
                        ROOT/'surface/tests/results/Reference.lean',generated,'surface_export',','.join(map(str,case['inputs']))]).stdout)
                    wanted=expected_reference(case)
                    assert observed==wanted,(case['id'],observed,wanted)
                    report['reference'].append(dict(strategy=strategy,entry=entry,id=case['id'],observed=observed))
                for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                    label=prefix+'-'+profile;binary=native(label,path,flags);observations=[]
                    for case in selected:
                        observed=json.loads(run(label+'-'+case['id'],[binary,*inputs(case)]).stdout)
                        assert observed==case['expected'],(case['id'],observed,case['expected'])
                        observations.append(dict(id=case['id'],observed=observed))
                    report['native'][label]=observations;save()
        changed=out/'wrong-break.surface.vive';needle='if mode == 3 && i == 2 { break; }';assert source.count(needle)==1
        changed.write_text(source.replace(needle,'if mode == 3 && i == 2 { total = total + Total(v); break; }'))
        path=emit('wrong-break','shared','run',source=changed);binary=native('wrong-break',path,['-O2'])
        case=next(c for c in cases if c['id']=='break-preserves-reader')
        observed=json.loads(run('wrong-break-observe',[binary,*inputs(case)]).stdout)
        assert observed!=case['expected'] and observed['value']==5
        assert observed['events']==case['expected']['events'] and observed['finalizations']==1 and observed['live']==0
        report['controls'].append(dict(id='include-value-after-break',admitted=True,detected=True,observed=observed))
        report['source_state_end']=source_state()
        if args.require_clean_source:
            assert report['source_state_start']==report['source_state_end'], 'tracked source changed during replay'
        report.update(status='passed',passed=True,case_count=len(cases),limitations=[
            'One retained synchronous owner; no acquisitions within loops, owner replacement, loans or cancellation.',
            'Reference read-position model and native temporary-file observer are separate finite evidence.',
            'No general termination, arbitrary loop invariant, OS-fault cleanup or native-refinement proof.'])
        save();print(f'PASS: {len(cases)*2} reference/{len(cases)*6} native observations, {len(refusals)} source refusals, eight grants and admitted break control');return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
