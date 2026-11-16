#!/usr/bin/env python3
"""Independent owning-outcome cases through actual Surface/Core/native paths."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]; CORE=ROOT/'core'
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
PROVIDER=CORE/'design/protocol-obligations/regolith/cursor.vive'


def model(case):
    config=case['provider']
    close=f"set why {config['close_code']}\n  return err"
    if not config['force_close_refused']:
        close='eq outcome 0 else failed\n  return ok\nfailed:\n  '+close
    bodies={
        'raw_begin':'return err' if config['begin_refused'] else 'set t key\n  return ok',
        'raw_open':'return err' if config['open_refused'] else 'set h t\n  return ok',
        'raw_close':close,
        'raw_release':'drop h\n  return '+('err' if config['release_refused'] else 'ok'),
        'raw_abort':'drop t\n  return '+('err' if config['abort_refused'] else 'ok'),
        'raw_commit':'return err',
    }
    text=PROVIDER.read_text()
    def replace(match):
        name,signature=match.groups()
        return f'private proc {name} {signature}\n  {bodies.pop(name)}\nend'
    text=re.sub(r'^private foreign trusted nounwind proc (\w+) c \w+ (.*)$',replace,text,flags=re.M)
    assert not bodies
    return text


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--temporary-outputs',action='store_true',help='qualify the opt-in emitter through unchanged literal histories')
    parser.add_argument('--variant',choices=('base','reversed','scalar-first','retained-guard'),default='base')
    parser.add_argument('--client',choices=('returned','retained'),default='returned')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--lazy-locals',action='store_true')
    args=parser.parse_args()
    if args.lazy_locals:args.temporary_outputs=True
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH'],
         'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'}
    corpus=HERE if args.client == 'returned' else HERE.parent/'retained'
    if (args.client == 'retained' and args.variant not in ('base','retained-guard') or
            args.client == 'returned' and args.variant == 'retained-guard'):
        parser.error('the source variant must belong to the selected client')
    cases=json.loads((HERE/'cases.json').read_text())['cases']
    if args.client == 'retained':
        extension=json.loads((corpus/'cases.json').read_text())
        assert extension['shared_case_count'] == len(cases)
        assert extension['additional_case_count'] == len(extension['additional_cases'])
        cases += extension['additional_cases']
    if args.variant == 'retained-guard':
        cases=json.loads((corpus/'guard-cases.json').read_text())['cases']
    elif args.variant != 'base':
        selected={'ordinary-success','close-error-zero','close-error-upper-bound','zero-close-and-release-errors',
                  'trap-after-zero-close-error','returned-cause-guard-needs-held-finalizer','trap-before-close'}
        cases=[case for case in cases if case['id'] in selected]
    source_path=corpus/'program.vive'
    library_path=corpus/'library.vive'
    library_text=library_path.read_text()
    if args.variant != 'base':
        text=source_path.read_text()
        if args.variant == 'reversed':
            text=text.replace('sum Closed { Ok(HeldCursor), Err(HeldCursor,Code) }',
                              'sum Closed { Err(HeldCursor,Code), Ok(HeldCursor) }')
        elif args.variant == 'scalar-first':
            text=text.replace('Err(HeldCursor,Code)', 'Err(Code,HeldCursor)').replace('Err(held,e)', 'Err(e,held)')
        else:
            text=text.replace('Err(Transaction)', 'Err(Transaction,Small)').replace('Err(retained)', 'Err(retained,_)')
            text=text.replace('open_cursor(take txn:Transaction)', 'guarded_open(take txn:Transaction,key:Key)')
            text=text.replace('open_cursor(txn)', 'guarded_open(txn,key)')
            library_text+='''
proc guarded_open in txn:Transaction key:word live?:LiveCursor why?:word ok key live err key txn why
  call open_cursor txn live else refused
  return ok
refused:
  set why key
  return err
end
'''
            library_path=out/'guarded-library.vive'
            library_path.write_text(library_text.replace('../../../../core/design/protocol-obligations/regolith/cursor.vive',os.path.relpath(PROVIDER,library_path.parent)))
        source_path=out/'variant.surface.vive';source_path.write_text(text)
    report=dict(status='running',passed=False,freeze_commit='72789ec' if args.client == 'returned' else '163cf63',generated_from_surface=True,reference=[],native={},rejections=[],controls=[])
    report['client']=args.client
    report['source_variant']=args.variant
    report['postimplementation_variant']=args.variant != 'base'
    if args.temporary_outputs:
        report['storage_compiler_revision'] = LAST_PYTHON
        report['experimental_emission']='lazy-scalar-v1' if args.lazy_locals else 'temporary-words-v1'
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit {p.returncode}: {p.stderr[-1800:]}')
        return p
    def emit(label,strategy,library=library_path,directory=out,source=source_path):
        path=directory/(label+'.vive')
        if args.temporary_outputs:
            interface=directory/(label+'.interface.json')
            interface.write_text(run(label+'-declarations',[CORE/'.lake/build/bin/declarations',library]).stdout)
            result=json.loads(run(label+'-surface',[sys.executable,ROOT/'surface/tests/temporary-words/emit.py',
                source,'--provider',library,'--interface',interface,'--entry','run',
                '--calls',strategy,'--output',path,*(['--lazy-locals'] if args.lazy_locals else [])]).stdout)
            assert result['status']=='experimental-emission' and result['temporary_outputs']
        else:
            run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--core-library',library,
                '--lake',lake,'--entry','run','--calls',strategy,'--output',path])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,flags):
        c=out/(label+'.c');binary=out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_transition','--trust-foreign-module',PROVIDER]).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,HERE/'observer.c','-o',binary]);return binary
    def inputs(case):
        return [*case['inputs'],*(int(case['provider'][name]) for name in
            ('begin_refused','open_refused','close_code','force_close_refused','release_refused','abort_refused'))]
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),compiler=run('cc',[cc,'--version']).stdout.splitlines()[0])
        source=source_path.read_text()
        refusals=json.loads((corpus/'rejections.json').read_text())['cases'] if args.variant == 'base' else []
        for case in refusals:
            assert source.count(case['replace'])==1
            path=out/(case['id']+'.surface.vive');path.write_text(source.replace(case['replace'],case['with_text']))
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',path,'--core-library',corpus/'library.vive','--lake',lake],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            path=emit(strategy,strategy)
            for grant in (None,corpus/'library.vive'):
                label=strategy+('-ungranted' if grant is None else '-wrong-grant')
                command=[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_transition']
                if grant:command+=['--trust-foreign-module',grant]
                denied=run(label,command,1)
                assert not denied.stdout and 'requires host trust' in denied.stderr
                report['rejections'].append(dict(id=label,stdout_empty=True))
            for case in cases:
                directory=out/(strategy+'-'+case['id']);directory.mkdir()
                (directory/'provider.vive').write_text(model(case))
                library=directory/'library.vive';library.write_text(library_text.replace('../../../../core/design/protocol-obligations/regolith/cursor.vive','provider.vive'))
                generated=emit(strategy+'-'+case['id'],strategy,library,directory)
                observed=json.loads(run(strategy+'-'+case['id']+'-ref',[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',generated,'surface_export',','.join(map(str,case['inputs']))]).stdout)
                wanted=dict(inputs=case['inputs'],ok=case['expected']['status']=='returned',words=case['expected']['words'],fault=None)
                assert observed==wanted,(case['id'],observed,wanted)
                report['reference'].append(dict(strategy=strategy,id=case['id'],observed=observed))
            for profile,flags in {'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                label=strategy+'-'+profile;binary=native(label,path,flags);observations=[]
                for case in cases:
                    observed=json.loads(run(label+'-'+case['id'],[binary,*inputs(case)]).stdout)
                    assert observed==case['expected'],(case['id'],observed,case['expected'])
                    observations.append(dict(id=case['id'],observed=observed))
                report['native'][label]=observations;save()
        changed=out/'lost-close-cause.surface.vive'
        changed.write_text(source.replace('combine(Err(e),finish_held(held))','combine(Ok(0),finish_held(held))'))
        path=emit('source-edit','shared',source=changed);binary=native('source-edit',path,['-O2'])
        case=next(c for c in cases if c['id']=='zero-close-and-release-errors')
        observed=json.loads(run('source-edit-observe',[binary,*inputs(case)]).stdout)
        assert observed['words']==[2,1,0] and observed!=case['expected']
        assert observed['events']==case['expected']['events']
        report['controls'].append(dict(id='discard-zero-close-cause',admitted=True,detected=True,observed=observed))
        report.update(status='passed',passed=True,case_count=len(cases),limitations=[
            ('One opaque input transfers into the new success slot or retained input refusal slot; immediate private matching only.'
             if args.client == 'retained' else 'One consumed opaque input and the same returned owner slot on both exits; immediate private matching only.'),
            'No copied/stored/public owning outcomes, multiple simultaneous owners, loans or cancellation.',
            'Instrumented synchronous provider and checked reference model, not actual database/OS execution.',
            'Modeled Surface traps only. Core/native faults and general native correctness remain outside the gate.'])
        save();print(f'PASS: {len(cases)*2} reference/{len(cases)*6} native cases, {len(refusals)} source refusals, four authority refusals, source-edit control');return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1

if __name__=='__main__':raise SystemExit(main())
