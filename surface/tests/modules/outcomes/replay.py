#!/usr/bin/env python3
"""Execute nominal module outcomes through both Core routes and the word ABI."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
CORE=ROOT/'core'
sys.path.insert(0,str(ROOT/'surface/tests'))
from propagation.transport import caller


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--cc',required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute();cc=shutil.which(args.cc)
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus=json.loads((HERE/'cases.json').read_text())
    holdouts=json.loads((HERE/'binding-holdouts.json').read_text())
    corpus['dimensions'].update(holdouts['dimensions'])
    cases=corpus['cases']+holdouts['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    report=dict(status='running',passed=False,freeze_commit='7e28e146',holdout_freeze_commit='53c5372d',
        core_tools_built_from=args.core_tools_built_from,reference=[],native={},rejections=[],controls=[])

    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temporary=args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(args.report)

    def run(label,argv,code=0):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout);(out/(label+'.stderr')).write_text(result.stderr)
        if '-sanitized-' in label and not label.endswith(('-cc', '-export')) and result.stderr:
            raise RuntimeError(f'{label}: sanitizer execution emitted stderr: {result.stderr[-1800:]}')
        if result.returncode!=code:raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1800:]}')
        return result.stdout if code==0 else result.stderr

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0,'commit tracked source first'
        def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
        return dict(commit=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),tracked_clean=True)

    def copy_sources(root):
        root.mkdir()
        for path in HERE.glob('*.vive'):shutil.copy(path,root/path.name)

    def emit(label,source,entry,strategy):
        path=out/(label+'.vive')
        run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
            '--calls',strategy,'--output',path,'--map',out/(label+'.map.json')])
        run(label+'-check',[CORE/'.lake/build/bin/vive','check',path])
        return path

    def reference(label,path,selected):
        text=run(label,[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
            path,'surface_export',*[c['inputs'][0] for c in selected]])
        return [json.loads(line) for line in text.splitlines()]

    def native(label,path,width,flags):
        source=out/(label+'.c');binary=out/(label+'.bin');adapter=out/(label+'-caller.c')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_outcome']))
        adapter.write_text(caller(1,width))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,adapter,'-o',binary])
        return binary

    save()
    try:
        report['source_state_start']=state();report['git_base']=report['source_state_start']['commit']
        report['compiler']=run('cc-version',[cc,'--version']).splitlines()[0]
        for case in refusals:
            root=out/case['id'];copy_sources(root);(root/'entry.vive').write_text(case['source'])
            for path,text in case.get('files',{}).items():(root/path).write_text(text)
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',root/'entry.vive'],2))['diagnostic']
            assert diagnostic['code']==case['diagnostic'] and diagnostic['source']==case['origin']
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for variant in corpus['root_variants']:
            for strategy in ('inline','shared'):
                for entry in dict.fromkeys(c['entry'] for c in cases):
                    selected=[c for c in cases if c['entry']==entry]
                    label=Path(variant).stem+'-'+strategy+'-'+entry
                    path=emit(label,HERE/variant,entry,strategy)
                    observations=reference(label+'-reference',path,selected)
                    expected=[dict(inputs=c['inputs'],ok=c['expected']['status']=='returned',
                        words=c['expected']['words'],fault=None) for c in selected]
                    assert observations==expected,(label,observations,expected)
                    report['reference'] += [dict(variant=variant,strategy=strategy,id=c['id'],observed=o)
                                             for c,o in zip(selected,observations)]
                    for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                        name=label+'-'+profile;binary=native(name,path,corpus['dimensions'][entry],flags);rows=[]
                        for case in selected:
                            observed=json.loads(run(name+'-'+case['id'],[binary,*case['inputs']]))
                            wanted=dict(inputs=case['inputs'],ok=case['expected']['status']=='returned',words=case['expected']['words'],fault=None)
                            assert observed==wanted,(name,case['id'],observed,wanted)
                            rows.append(dict(id=case['id'],observed=observed))
                        report['native'][name]=rows
                    save()
        root=out/'swapped-payloads';copy_sources(root);dependency=root/'outcomes.vive';text=dependency.read_text()
        assert text.count('return Pair(0,1);')==1;dependency.write_text(text.replace('return Pair(0,1);','return Pair(1,0);'))
        path=emit('swapped-payloads',root/'entry.vive','direct','shared')
        case=next(c for c in cases if c['id']=='direct-2')
        modeled=reference('swapped-payloads-reference',path,[case])[0]
        binary=native('swapped-payloads',path,3,['-O2']);observed=json.loads(run('swapped-payloads-observe',[binary,2]))
        wrong=dict(inputs=[2],ok=True,words=[2,1,0],fault=None)
        assert modeled==wrong and observed==wrong and observed['words']!=case['expected']['words']
        report['controls']=[dict(id='swapped-error-payloads',admitted=True,detected=True,reference=modeled,native=observed)]
        report['source_state_end']=state();assert report['source_state_start']==report['source_state_end']
        report.update(status='passed',passed=True,case_count=len(cases),
            limitations=['Finite named-outcome module qualification; both roots and call strategies execute independently.',
                        'No new constructor syntax, Core primitive, resource connector or token-efficiency claim; existing named-outcome word ABI.'])
        save();print(f'PASS: {len(cases)*4} reference / {len(cases)*12} native; thirteen refusals and admitted payload mutation')
        return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
