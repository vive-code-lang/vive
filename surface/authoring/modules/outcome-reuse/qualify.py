#!/usr/bin/env python3
"""Qualify independent flat/modular sources before source-cost comparison."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
sys.path.insert(0,str(ROOT/'surface/tests'))
from propagation.transport import caller
ARMS = ('surface-modular', 'surface-flat', 'core-modular', 'core-flat')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--selected-core', action='store_true', help='qualify the later conditional-select Core controls only')
    args = parser.parse_args()
    out = args.artifacts.resolve();out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus = json.loads((HERE/'cases.json').read_text())
    cases = corpus['cases']
    arms = ('core-selected-modular', 'core-selected-flat') if args.selected_core else ARMS
    report = dict(status='running', passed=False, protocol_commit='634cbfc5',
        core_tools_built_from=args.core_tools_built_from, reference={}, native={}, controls=[], arms=list(arms))

    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        temporary = args.report.with_suffix('.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(args.report)

    def run(label, argv):
        result = subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        if '-sanitized-' in label and not label.endswith(('-cc', '-export')) and result.stderr:
            raise RuntimeError(f'{label}: sanitizer execution emitted stderr: {result.stderr[-1800:]}')
        if result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1800:]}')
        return result.stdout

    def state():
        assert subprocess.run(['git','diff','--quiet','HEAD','--'],cwd=ROOT).returncode==0,'commit all tracked changes first'
        def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
        return dict(commit=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),tracked_clean=True)

    def reference(label, path, entry, selected):
        text = run(label,[lake,'env','lean','--run',ROOT/'surface/tests/results/Reference.lean',
            path,entry,*[','.join(map(str,c['inputs'])) for c in selected]])
        return [json.loads(line) for line in text.splitlines()]

    def native(label, path, entry, flags):
        source = out/(label+'.c');binary = out/(label+'.bin');adapter=out/(label+'-caller.c')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,entry,'vive_outcome']))
        adapter.write_text(caller(corpus['input_arity'],corpus['output_width']))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,adapter,'-o',binary])
        return binary

    save()
    try:
        report['source_state_start'] = state()
        report['git_base'] = report['source_state_start']['commit']
        report['compiler'] = run('cc-version',[cc,'--version']).splitlines()[0]
        report['source_paths'] = [p.relative_to(ROOT).as_posix() for arm in arms for p in sorted((HERE/arm).glob('*.vive'))]
        for arm in arms:
            for client in range(1,9):
                selected = [c for c in cases if c['client']==client]
                source = HERE/arm/f'client{client}.vive'
                for strategy in (('inline','shared') if arm.startswith('surface') else ('direct',)):
                    label = f'{arm}-{strategy}-{client}'
                    path, entry = source, 'run'
                    if arm.startswith('surface'):
                        path, entry = out/(label+'.vive'), 'surface_export'
                        run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry','run',
                            '--calls',strategy,'--output',path,'--map',out/(label+'.map.json')])
                    run(label+'-check',[CORE/'.lake/build/bin/vive','check',path])
                    observations = reference(label+'-reference',path,entry,selected)
                    expected = [dict(inputs=c['inputs'],ok=c['expected']['status']=='returned',
                        words=c['expected']['words'],fault=None) for c in selected]
                    assert observations==expected,(label,observations,expected)
                    report['reference'][label] = [dict(id=c['id'],observed=o) for c,o in zip(selected,observations)]
                    for profile,flags in {'O0':['-O0'], 'O2':['-O2'],
                            'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer']}.items():
                        name = label+'-'+profile;binary = native(name,path,entry,flags);rows = []
                        for case in selected:
                            observed = json.loads(run(name+'-'+case['id'],[binary,','.join(map(str,case['inputs']))]))
                            wanted=dict(inputs=case['inputs'],ok=case['expected']['status']=='returned',words=case['expected']['words'],fault=None)
                            assert observed==wanted,(name,case['id'],observed,wanted)
                            rows.append(dict(id=case['id'],observed=observed))
                        report['native'][name] = rows
                    save()
        changed=out/'wrong-helper';shutil.copytree(HERE/('core-selected-modular' if args.selected_core else 'core-modular'),changed)
        library=changed/'library.vive';text=library.read_text()
        if args.selected_core:
            old='  select.eq second flags 3 cleanup 0'
            assert text.count(old)==1
            library.write_text(text.replace(old,'  select.eq first flags 3 cleanup first\n  select.eq second flags 3 primary 0'))
        else:
            assert text.count('  set second cleanup')==1
            library.write_text(text.replace('  set second cleanup','  set first cleanup\n  set second primary'))
        path=changed/'client1.vive'
        run('wrong-helper-check',[CORE/'.lake/build/bin/vive','check',path])
        case=next(c for c in cases if c['id']=='client1-3-2-6')
        modeled=reference('wrong-helper-reference',path,'run',[case])[0]
        binary=native('wrong-helper',path,'run',['-O2'])
        observed=json.loads(run('wrong-helper-observe',[binary,'3,2,6']))
        wrong=dict(inputs=[3,2,6],ok=True,words=[3,6,2],fault=None)
        assert modeled==wrong and observed==wrong and observed['words']!=case['expected']['words']
        report['controls']=[dict(id='swapped-error-causes',admitted=True,detected=True,reference=modeled,native=observed)]
        report['source_state_end'] = state()
        assert report['source_state_start']==report['source_state_end'],'source changed during qualification'
        report.update(status='passed',passed=True,independent_cases=len(cases),
            reference_observations=sum(map(len,report['reference'].values())),
            native_observations=sum(map(len,report['native'].values())),
            limitations=['Visible pure error-policy development tasks; no whole-agent, runtime-performance or deployment-size claim.',
                'Generated Core is never an authored-source denominator; every imported library body is counted later.',
                'Finite reference/native observations do not prove universal equivalence or native correctness.'])
        save();print(f"PASS: {report['reference_observations']} reference / {report['native_observations']} native observations")
        return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
