#!/usr/bin/env python3
"""Frozen multi-file Surface behavior through real Core, Reference and native C."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
CORE=ROOT/'core'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--cc',default='clang')
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--report',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--edited',action='store_true',help='execute the frozen root-body edit and stale dependency retry')
    args=parser.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    lake=Path(shutil.which(args.lake) or args.lake).absolute()
    cc=shutil.which(args.cc)
    env={**os.environ,'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus=json.loads((HERE/('edited-cases.json' if args.edited else 'cases.json')).read_text())
    cases=corpus['cases']
    refusals=json.loads((HERE/'rejections.json').read_text())['cases']
    report=dict(status='running',passed=False,freeze_commit='b9557713' if args.edited else 'b5cb22cf',
        core_tools_built_from=args.core_tools_built_from,reference=[],native={},rejections=[],controls=[])

    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temp=args.report.with_suffix('.tmp')
        temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(args.report)

    def run(label,argv,code=0):
        result=subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        if '-sanitized-' in label and not label.endswith(('-cc', '-export')) and result.stderr:
            raise RuntimeError(f'{label}: sanitizer execution emitted stderr: {result.stderr[-1800:]}')
        if result.returncode!=code:
            raise RuntimeError(f'{label}: exit{result.returncode}: {result.stderr[-1800:]}')
        return result

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0,'requires committed source'
        def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
        return dict(commit=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),tracked_clean=True)

    def emit(label,source,entry,strategy):
        path=out/(label+'.vive')
        run(label+'-surface',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
                             '--calls',strategy,'--output',path,'--map',out/(label+'.map.json')])
        run(label+'-core',[CORE/'.lake/build/bin/vive','check',path])
        return path

    def reference(label,path,selected):
        result=run(label,[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
                         path,'surface_export',*[str(c['inputs'][0]) for c in selected]])
        return [json.loads(line) for line in result.stdout.splitlines()]

    def native(label,path,flags):
        source=out/(label+'.c');binary=out/(label+'.bin')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,
                                              'surface_export','vive_module']).stdout)
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,HERE/'observer.c','-o',binary])
        return binary

    save()
    try:
        report['source_state_start']=state()
        report.update(git_base=report['source_state_start']['commit'],compiler=run('cc',[cc,'--version']).stdout.splitlines()[0])
        source=HERE/'fixtures/entry.vive'
        if args.edited:
            root=out/'edited';shutil.copytree(HERE/'fixtures',root);source=root/'entry.vive'
            inspect=[ROOT/'.venv/bin/python',ROOT/'surface/tools/edit.py','inspect',source,'--entry','run']
            before=json.loads(run('edit-inspect',inspect).stdout)
            body=out/'replacement.txt';body.write_text(corpus['replacement'])
            applied=json.loads(run('edit-apply',[ROOT/'.venv/bin/python',ROOT/'surface/tools/edit.py','apply',source,
                '--entry','run','--expect',before['revision'],'--body-file',body]).stdout)
            after=json.loads(run('edit-inspect-after',inspect).stdout)
            assert applied['status']=='applied' and applied['revision']==after['revision']!=before['revision']
            assert after['body']==corpus['replacement'] and after['revision_scope']=='complete-module-source-graph'
            for dependency in (HERE/'fixtures').glob('*.vive'):
                if dependency.name!='entry.vive':assert (root/dependency.name).read_bytes()==dependency.read_bytes()
            report['edit']=dict(before=before,applied=applied,after=after,dependencies_unchanged=True)
        for case in refusals:
            root=out/case['id'];shutil.copytree(HERE/'fixtures',root)
            (root/'entry.vive').write_text(case['source'])
            for path,text in case['files'].items():(root/path).write_text(text)
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',root/'entry.vive'],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'],(case['id'],diagnostic)
            assert diagnostic['source'] in ('entry.vive','units.vive','b.vive'),diagnostic
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        for strategy in ('inline','shared'):
            for entry in dict.fromkeys(c['entry'] for c in cases):
                selected=[c for c in cases if c['entry']==entry]
                label=strategy+'-'+entry
                path=emit(label,source,entry,strategy)
                observations=reference(label+'-ref',path,selected)
                wanted=[dict(inputs=c['inputs'],ok=c['expected']['status']=='returned',
                             words=c['expected']['words'],fault=None) for c in selected]
                assert observations==wanted,(label,observations,wanted)
                report['reference'] += [dict(strategy=strategy,id=c['id'],observed=o) for c,o in zip(selected,observations)]
                for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                        'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                    name=label+'-'+profile;binary=native(name,path,flags);rows=[]
                    for case in selected:
                        observed=json.loads(run(name+'-'+case['id'],[binary,*case['inputs']]).stdout)
                        assert observed==case['expected'],(case['id'],observed,case['expected'])
                        rows.append(dict(id=case['id'],observed=observed))
                    report['native'][name]=rows
                save()
        # A private-body edit keeps the public signature and admits, but changes behavior.
        root=out/'changed-dependency';shutil.copytree(source.parent,root)
        if args.edited:
            before_edit=json.loads(run('dependency-inspect',[ROOT/'.venv/bin/python',ROOT/'surface/tools/edit.py',
                'inspect',root/'entry.vive','--entry','run']).stdout)
            root_bytes=(root/'entry.vive').read_bytes()
        units=root/'units.vive';text=units.read_text();assert text.count('n + 1')==1
        units.write_text(text.replace('n + 1','n + 2'))
        before=json.loads(run('original-api',[ROOT/'surface/vive','api',source,'--entry','run']).stdout)
        after=json.loads(run('changed-api',[ROOT/'surface/vive','api',root/'entry.vive','--entry','run']).stdout)
        assert before==after,'a private body changed the closed public contract'
        if args.edited:
            rejected=json.loads(run('stale-dependency-retry',[ROOT/'.venv/bin/python',ROOT/'surface/tools/edit.py',
                'apply',root/'entry.vive','--entry','run','--expect',before_edit['revision'],'--body-file',body],2).stderr)
            assert rejected['code']==corpus['dependency_edit']['stale_edit']
            assert (root/'entry.vive').read_bytes()==root_bytes
            report['stale_edit']=dict(rejected=rejected,root_unchanged=True)
        path=emit('changed',root/'entry.vive','run','shared')
        case=next(c for c in cases if c['id']=='run-0')
        modeled=reference('changed-ref',path,[case])[0]
        binary=native('changed',path,['-O2'])
        observed=json.loads(run('changed-observe',[binary,0]).stdout)
        assert modeled==dict(inputs=[0],ok=True,words=[0,2],fault=None)
        assert observed==dict(status='returned',words=[0,2]) and observed!=case['expected']
        report['controls'].append(dict(id='private-dependency-body',admitted=True,detected=True,
            public_contract_unchanged=True,reference=modeled,native=observed))
        report['source_state_end']=state()
        assert report['source_state_start']==report['source_state_end'],'source changed during replay'
        report.update(status='passed',passed=True,case_count=len(cases),limitations=[
            'Finite pure module profile; resources, Core bindings, named sums and generic imports excluded.',
            'Independent literal oracle; admitted private-body mutation detects changed execution with unchanged API.',
            'Filesystem, source-map and edit-freshness checks are separate from these execution observations.',
            'No whole-agent token, compile-time, runtime-performance or native-refinement claim.'])
        save();print(f'PASS: {len(cases)*2} Reference / {len(cases)*6} native; {len(refusals)} refusals and admitted dependency edit')
        return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
