#!/usr/bin/env python3
"""Independent private-outcome arguments through Surface, Core and native C."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2];CORE=ROOT/'core'
sys.path.insert(0,str(HERE.parent))
from propagation.transport import caller

DIMENSIONS={'combine':(3,3),'copy':(2,3),'nested':(2,3),'project':(3,1),'flip':(1,1)}


def wanted(case):
    e=case['expected']
    return dict(inputs=case['inputs'],ok=e['status']=='returned',words=e.get('words',[]),fault=None)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True);parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    cc=shutil.which(args.cc);lake=Path(shutil.which(args.lake) or args.lake).absolute()
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    report=dict(status='running',passed=False,generated_from_surface=True,source_freeze_commit='3d04356',
        diagnostic_correction='738ffa6',runs=[],rejections=[],controls=[],promoted_sources=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp');temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)
    def run(label,argv,code=0):
        p=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(p.stdout);(out/(label+'.stderr')).write_text(p.stderr)
        if p.returncode!=code:raise RuntimeError(f'{label}: exit {p.returncode}: {p.stderr[-1600:]}')
        return p
    def emit(label,entry,strategy,source=HERE/'program.vive'):
        path=out/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
            '--calls',strategy,'--output',path,'--map',path.with_suffix('.map.json')])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path]);return path
    def native(label,path,entry,flags):
        c=out/(label+'.c');adapter=out/(label+'-caller.c');binary=out/label
        c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']).stdout)
        adapter.write_text(caller(*DIMENSIONS[entry]))
        run(label+'-compile',[cc,'-std=c11',*flags,'-I',CORE/'runtime',c,adapter,'-o',binary]);return binary
    save()
    try:
        report.update(git_base=run('git',['git','rev-parse','HEAD']).stdout.strip(),
            compiler=run('cc',[cc,'--version']).stdout.splitlines()[0],lake=run('lake',[lake,'--version']).stdout.strip())
        cases=json.loads((HERE/'cases.json').read_text())['cases'];report['case_count']=len(cases)
        profiles={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}
        for strategy in ('inline','shared'):
            for entry,(arity,width) in DIMENSIONS.items():
                selected=[c for c in cases if c['entry']==entry]
                assert all(len(c['inputs'])==arity and (c['expected']['status']=='trap' or len(c['expected']['words'])==width) for c in selected)
                inputs=[','.join(map(str,c['inputs'])) for c in selected];expected=[wanted(c) for c in selected]
                label=strategy+'-'+entry;path=emit(label,entry,strategy)
                observed=[json.loads(line) for line in run(label+'-ref',[lake,'env','lean','--run',HERE.parent/'results/Reference.lean',path,'surface_export',*inputs]).stdout.splitlines()]
                assert observed==expected,(label,'reference',observed,expected)
                for profile,flags in profiles.items():
                    binary=native(label+'-'+profile,path,entry,flags)
                    observed=[json.loads(line) for line in run(label+'-'+profile,[binary,*inputs]).stdout.splitlines()]
                    assert observed==expected,(label,profile,observed,expected)
                report['runs'].append(dict(strategy=strategy,entry=entry,cases=len(selected),reference='passed',native=dict.fromkeys(profiles,'passed')));save()
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            path=out/(case['id']+'.surface.vive');path.write_text(case['source'])
            if case['id']=='unresolved-private-outcome':
                for strategy in ('inline','shared'):
                    emit('promoted-'+strategy,'run',strategy,source=path)
                report['promoted_sources'].append(dict(id=case['id'],previous='S_TYPE',current='Core-admitted',
                    strategies=['inline','shared'],behavior_corpus='surface/tests/inference/outcomes/'))
                continue
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',path],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        path=out/'swap-arguments.vive';text=(out/'shared-combine.vive').read_text()
        match=re.search(r'call surface_fn_1 (\w+) (\w+) (\w+) (\w+) (\w+) (\w+) (\w+) ->',text);assert match
        a,b,c,d,*outputs=match.groups()
        path.write_text(text.replace(match[0],f'call surface_fn_1 {c} {d} {a} {b} {" ".join(outputs)} ->'))
        run('swap-check',[CORE/'.lake/build/bin/vive','check',path])
        binary=native('swap',path,'combine',['-O2'])
        observed=json.loads(run('swap-run',[binary,'3,1,2']).stdout)
        assert observed['ok'] and observed['words']==[3,2,1]
        report['controls'].append(dict(id='swap-outcome-arguments',admitted=True,detected=True,observed=observed))
        # Replace only the callee's private parameter references with the
        # caller's original Result slots. The source-map identifies this helper;
        # the independent expected result still comes from the frozen corpus.
        path=out/'alias-parameter.vive';original=out/'inline-copy.vive';lines=original.read_text().splitlines()
        mapping=json.loads(original.with_suffix('.map.json').read_text())
        if isinstance(mapping,dict):mapping=mapping['mappings']
        helper_line=next(i for i,line in enumerate((HERE/'program.vive').read_text().splitlines(),1) if line.startswith('replace('))
        locations=[m['core_line']-1 for m in mapping if m['line']==helper_line]
        copies=[]
        for index in locations[:2]:
            match=re.fullmatch(r'\s*set (\w+) (\w+)',lines[index]);assert match
            local,snapshot=match.groups()
            earlier=next(re.fullmatch(r'\s*set '+snapshot+r' (\w+)',line) for line in reversed(lines[:index]) if re.fullmatch(r'\s*set '+snapshot+r' (\w+)',line))
            copies.append((local,earlier[1]))
        for index in locations:
            for local,actual in copies:lines[index]=re.sub(r'\b'+local+r'\b',actual,lines[index])
        path.write_text('\n'.join(lines)+'\n')
        run('alias-check',[CORE/'.lake/build/bin/vive','check',path])
        binary=native('alias',path,'copy',['-O2'])
        observed=json.loads(run('alias-run',[binary,'0,1']).stdout)
        assert observed['ok'] and observed['words']!=[2,3,0]
        report['controls'].append(dict(id='alias-private-parameter',admitted=True,detected=True,observed=observed))
        report.update(status='passed',passed=True,limitations=['Explicit private copyable-outcome control; one historical source separately promoted by exact inference. No public outcome ABI or owner payloads.',
            'Finite reference/native tests; compiler and runtime are trusted. Live-owner helper integration is separate.'])
        save();print(f"PASS: {len(cases)*2} reference, {len(cases)*6} native, {len(report['rejections'])} refusals, two mutations");return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1

if __name__=='__main__':raise SystemExit(main())
