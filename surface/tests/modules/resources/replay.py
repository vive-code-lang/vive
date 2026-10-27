#!/usr/bin/env python3
"""Replay encapsulated modules against the unchanged physical-owner oracle."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
NESTED = ROOT/'surface/tests/resources/nested'
LIBRARY = NESTED/'library.vive'
sys.path.insert(0, str(NESTED))
spec = importlib.util.spec_from_file_location('nested_resource_control', NESTED/'replay.py')
control = importlib.util.module_from_spec(spec); spec.loader.exec_module(control)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'): parser.add_argument('--'+name, required=True)
    for name in ('artifacts', 'report'): parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute(); cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus = json.loads((HERE/'corpus.json').read_text())
    cases = json.loads((ROOT/corpus['oracle']).read_text())['cases']
    refusals = json.loads((HERE/'rejections.json').read_text())['cases']
    assert len(cases) == corpus['case_count'] == 42
    report = dict(status='running', passed=False, freeze_commit='b28c45cc',
        core_tools_built_from=args.core_tools_built_from, reference={}, native={},
        rejections=[], grants=[], controls=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(args.report)

    def run(label, argv, code=0):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env,
                                capture_output=True, text=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        if '-sanitized-' in label and not label.endswith(('-cc', '-export')) and result.stderr:
            raise RuntimeError(f'{label}: sanitizer diagnostic: {result.stderr[-1800:]}')
        if result.returncode != code:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1800:]}')
        return result

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'], cwd=ROOT).returncode == 0
        def git(*args): return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()
        return dict(commit=git('rev-parse','HEAD'), tree=git('rev-parse','HEAD^{tree}'), tracked_clean=True)

    def emit(label, source, entry, strategy, library=LIBRARY, directory=out):
        path = directory/(label+'.vive')
        run(label+'-emit', [ROOT/'surface/vive','emit-core-export',source,
            '--entry',entry,'--calls',strategy,'--core-library',library,'--lake',lake,'--output',path])
        run(label+'-check', [CORE/'.lake/build/bin/vive','check',path])
        return path

    def native(label, path, flags):
        source = out/(label+'.c'); binary = out/(label+'.bin')
        source.write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC','export',
            path,'surface_export','vive_nested','--trust-foreign-module',LIBRARY]).stdout)
        run(label+'-cc', [cc,'-std=c11',*flags,'-I',CORE/'runtime',source,NESTED/'observer.c','-o',binary])
        return binary

    def reference(label, path, case):
        return json.loads(run(label, [lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
            path,'surface_export',','.join(map(str,case['inputs']))]).stdout)

    save()
    try:
        report['source_state_start'] = state(); report['git_base'] = report['source_state_start']['commit']
        report['compiler'] = run('cc-version',[cc,'--version']).stdout.splitlines()[0]
        for case in refusals:
            directory=out/case['id']; directory.mkdir()
            for source in HERE.glob('*.vive'): shutil.copy(source,directory/source.name)
            target=directory/case['target']; text=target.read_text()
            target.write_text(text+'\n'+case['append'] if 'append' in case else text.replace(*case['replace']))
            diagnostic=json.loads(run(case['id'],[ROOT/'surface/vive','check',directory/'entry.vive',
                '--core-library',LIBRARY,'--lake',lake],2).stderr)['diagnostic']
            assert diagnostic['code']==case['diagnostic'] and diagnostic['source']==case['target']
            report['rejections'].append(dict(id=case['id'],diagnostic=diagnostic))
        refused=json.loads(run('missing-library',[ROOT/'surface/vive','check',HERE/'entry.vive'],2).stderr)['diagnostic']
        assert refused['code']=='S_LIBRARY'; report['missing_library']=refused
        for root in corpus['roots']:
            for entry in corpus['entries']:
                for strategy in ('inline','shared'):
                    label=f'{Path(root).stem}-{entry}-{strategy}'
                    path=emit(label,HERE/root,entry,strategy)
                    for grant in (None,HERE/root):
                        name=label+('-ungranted' if grant is None else '-wrong-grant')
                        command=[CORE/'.lake/build/bin/nativeC','export',path,'surface_export','vive_nested']
                        if grant: command+=['--trust-foreign-module',grant]
                        denied=run(name,command,1)
                        assert not denied.stdout and 'requires host trust' in denied.stderr
                        report['grants'].append(dict(id=name,stdout_empty=True))
                    rows=[]
                    for case in cases:
                        name=label+'-'+case['id']; directory=out/name; directory.mkdir()
                        provider=directory/'library.vive'; provider.write_text(control.model_source(case['provider']))
                        modeled=emit(name,HERE/root,entry,strategy,provider,directory)
                        observed=reference(name+'-reference',modeled,case)
                        assert observed==control.expected_reference(case),(name,observed)
                        rows.append(dict(id=case['id'],observed=observed))
                    report['reference'][label]=rows; save()
                    for profile,flags in {'O0':['-O0'],'O2':['-O2'],
                            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                        name=label+'-'+profile; binary=native(name,path,flags); rows=[]
                        for case in cases:
                            observed=json.loads(run(name+'-'+case['id'],[binary,*control.provider_arguments(case)]).stdout)
                            assert observed==case['expected'],(name,case['id'],observed)
                            rows.append(dict(id=case['id'],observed=observed))
                        report['native'][name]=rows; save()
        case=next(c for c in cases if c['id']=='ordinary-0-distinct')
        original=out/'entry-run-inline.vive'; mutant=out/'wrong-owner.vive'
        mutant.write_text(control.wrong_owner(original.read_text()))
        run('wrong-owner-check',[CORE/'.lake/build/bin/vive','check',mutant])
        binary=native('wrong-owner',mutant,['-O2'])
        observed=json.loads(run('wrong-owner-observe',[binary,*control.provider_arguments(case)]).stdout)
        assert observed['words']==[0,9,0,0] and observed['events'][2]=='read:inner:ok:9'
        assert observed['finalizations']==[1,1] and observed['live']==[False,False]
        directory=out/'entry-run-inline-ordinary-0-distinct'
        modeled=directory/'wrong-owner.vive'
        modeled.write_text(control.wrong_owner((directory/'entry-run-inline-ordinary-0-distinct.vive').read_text()))
        run('wrong-owner-model-check',[CORE/'.lake/build/bin/vive','check',modeled])
        result=reference('wrong-owner-reference',modeled,case)
        assert result==dict(inputs=case['inputs'],ok=True,words=[0,9,0,0],fault=None)
        report['controls']=[dict(id='read-other-live-owner',admitted=True,detected=True,native=observed,reference=result)]
        report['source_state_end']=state(); assert report['source_state_start']==report['source_state_end']
        report.update(status='passed',passed=True,case_count=42,
            reference_count=sum(map(len,report['reference'].values())),
            native_count=sum(map(len,report['native'].values())),
            limitations=['Private unborrowed resources in value-exporting modules; existing LIFO/mode limits remain.',
                'Modeled Surface traps only; arbitrary provider faults, cancellation, public owners and imported transitions excluded.',
                'Values/custody use a finite provider model; physical handle identity/order use the separate native file observer.',
                'No native-refinement proof, general resource coverage or token-efficiency claim.'])
        save();print(f"PASS:{report['reference_count']} Reference/{report['native_count']} native, refusals/grants/mutation");return 0
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
