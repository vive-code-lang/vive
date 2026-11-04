#!/usr/bin/env python3
"""Replay independently frozen three-cause values through both Core emitters."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
TESTS = ROOT / 'surface/tests'
sys.path[:0] = [str(ROOT), str(TESTS)]
from parameters.replay import wanted
from propagation.transport import caller
from surface.tests.fixtures.sources import reverse_functions


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake', required=True); p.add_argument('--cc', default='clang')
    p.add_argument('--artifacts', type=Path, required=True); p.add_argument('--report', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    args = p.parse_args(); out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    cc, lake = shutil.which(args.cc), shutil.which(args.lake)
    report = dict(status='running', passed=False, source_freeze_commit='1cb2deb',
                  implementation_commit='8e15f99', observations=[], rejections=[], controls=[], standalone=[])
    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        tmp=args.report.with_suffix('.tmp'); tmp.write_text(json.dumps(report,indent=2)+'\n'); tmp.replace(args.report)
    def run(label, argv, code=0):
        r=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,capture_output=True,text=True,timeout=180)
        (out/(label+'.stdout')).write_text(r.stdout); (out/(label+'.stderr')).write_text(r.stderr)
        if r.returncode != code: raise RuntimeError(f'{label}: exit {r.returncode}: {r.stderr[-1600:]}')
        return r
    def rows(result): return [json.loads(line) for line in result.stdout.splitlines()]
    def emit(label, source, entry, strategy):
        path=out/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--calls',strategy,'--output',path])
        run(label+'-admission',[CORE/'.lake/build/bin/vive','check',path]); return path
    def native(label, path, arity, width, flags):
        c,adapter,binary=out/(label+'.c'),out/(label+'-caller.c'),out/(label+'.bin')
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']).stdout)
        adapter.write_text(caller(arity,width))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,adapter,'-o',binary]);return binary
    save()
    try:
        if not cc or not lake: raise RuntimeError('Pinned Lake and C compiler required')
        lake=str(Path(lake).absolute());env={**os.environ,'PATH':str(Path(lake).parent)+os.pathsep+os.environ['PATH']}
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
                      core_tools_built_from=run('build-base',['git','rev-parse',args.core_tools_built_from+'^{commit}']).stdout.strip(),
                      compiler=run('cc-version',[cc,'--version']).stdout.splitlines()[0])
        run('core-source-diff',['git','diff','--exit-code',report['core_tools_built_from'],'--','Vive','lakefile.toml','lean-toolchain','runtime'])
        corpus=json.loads((HERE/'cases.json').read_text())
        reverse=out/'reversed.surface.vive';reverse.write_text(reverse_functions((HERE/'program.vive').read_text()))
        profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}
        for order,source in [('original',HERE/'program.vive'),('reversed',reverse)]:
            for strategy in ('inline','shared'):
                for entry,(arity,width) in corpus['dimensions'].items():
                    if order=='reversed' and entry!='copied': continue
                    selected=[c for c in corpus['cases'] if c['entry']==entry]
                    inputs=[','.join(map(str,c['inputs'])) for c in selected];expected=[wanted(c) for c in selected]
                    label=order+'-'+strategy+'-'+entry;path=emit(label,source,entry,strategy)
                    reference=rows(run(label+'-reference',[lake,'env','lean','--run',TESTS/'results/Reference.lean',path,'surface_export',*inputs]))
                    assert reference==expected,(label,reference,expected)
                    row=dict(order=order,strategy=strategy,entry=entry,reference=reference,native={})
                    for profile,flags in profiles.items():
                        binary=native(label+'-'+profile,path,arity,width,flags)
                        observed=rows(run(label+'-'+profile,[binary,*inputs]));assert observed==expected,(label,profile,observed,expected)
                        row['native'][profile]=observed
                    report['observations'].append(row);save()
        for case in corpus['rejected']:
            source=out/(case['id']+'.refused.vive');source.write_text(case['source'])
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',source],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        # Reuse the original third-field declaration as an explicit promotion.
        source=out/'promoted.surface.vive'
        source.write_text('module t; domain N = 0..10; domain E = 20..21; sum S { A(N,N,N) }pub f()->N{return 0;}')
        for strategy in ('inline','shared'):emit('promoted-'+strategy,source,'f',strategy)
        report['promoted_sources']=[dict(id='three-field-declaration',previous='S_UNSUPPORTED',current='Core-admitted',strategies=['inline','shared'])]
        text=(out/'original-inline-copied.vive').read_text()
        # Imports/comments precede the public procedure. Change its output uses
        # only; leave the ABI declaration and output order intact.
        lines=text.splitlines();index=next(i for i,line in enumerate(lines) if line.startswith('proc surface_export '))
        outputs=re.findall(r'(\w+)\?:word',lines[index]);assert len(outputs)==4
        swap={outputs[2]:outputs[3],outputs[3]:outputs[2]}
        for i in range(index+1,len(lines)):lines[i]=re.sub(r'\b(?:'+ '|'.join(map(re.escape,swap))+r')\b',lambda m:swap[m[0]],lines[i])
        path=out/'swap-causes.vive';path.write_text('\n'.join(lines)+'\n')
        run('swap-admission',[CORE/'.lake/build/bin/vive','check',path])
        reference=rows(run('swap-reference',[lake,'env','lean','--run',TESTS/'results/Reference.lean',path,'surface_export','1,2,3']))
        binary=native('swap',path,3,4,['-O2']);observed=rows(run('swap',[binary,'1,2,3']))
        assert reference==observed and observed[0]['words']==[7,1,3,2]
        report['controls'].append(dict(id='swap-second-third-causes',admitted=True,detected=True,reference=reference,native=observed))
        text=(out/'original-inline-narrowed.vive').read_text()
        text,count=re.subn(r'^\s*le v\d+ 3 else \w+\n','',text,flags=re.M);assert count
        path=out/'unguarded-third.vive';path.write_text(text)
        run('unguarded-admission',[CORE/'.lake/build/bin/vive','check',path])
        reference=rows(run('unguarded-reference',[lake,'env','lean','--run',TESTS/'results/Reference.lean',path,'surface_export','4']))
        binary=native('unguarded',path,1,4,['-O2']);observed=rows(run('unguarded',[binary,'4']))
        assert reference==observed and observed[0]['ok'] and observed[0]['words']==[7,0,1,4]
        report['controls'].append(dict(id='drop-third-payload-guards',admitted=True,detected=True,reference=reference,native=observed))
        for values,expected in [([1,2,3],{'status':'ok','value':3}),([1,2,4],{'status':'trap'})]:
            observed=json.loads(run('standalone-'+str(values[-1]),[ROOT/'surface/vive','run',HERE/'program.vive','--entry','projected','--inputs',json.dumps(values)],code=0 if expected['status']=='ok' else 1).stdout)
            assert observed==expected,(values,observed)
            report['standalone'].append(dict(inputs=values,observed=observed))
        report.update(status='passed',passed=True,reference_count=sum(len(r['reference']) for r in report['observations']),
                      native_count=sum(len(v) for r in report['observations'] for v in r['native'].values()),
                      limitations=['Copyable three-field outcomes only; no resource count or cleanup-policy extension.',
                          'Finite observations and admitted mutations are not a proof of native refinement.',
                          'Supplied build revision/source comparison is not binary attestation.'])
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1
    save();print(f"PASS: {report['reference_count']} Reference /{report['native_count']} native,10 refusals,2 mutations");return 0


if __name__=='__main__':raise SystemExit(main())
