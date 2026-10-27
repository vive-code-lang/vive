#!/usr/bin/env python3
"""Qualify independent flat/modular sources before source-cost comparison."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
ARMS = ('surface-modular', 'surface-flat', 'core-modular', 'core-flat')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve();out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    env = {**os.environ, 'PATH':str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus = json.loads((HERE/'cases.json').read_text())
    cases = corpus['cases']
    report = dict(status='running', passed=False, protocol_commit='e51f8c6f',
        core_tools_built_from=args.core_tools_built_from, reference={}, native={}, controls=[])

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
            path,entry,*[c['inputs'][0] for c in selected]])
        return [json.loads(line) for line in text.splitlines()]

    def native(label, path, entry, flags):
        source = out/(label+'.c');binary = out/(label+'.bin')
        source.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',path,entry,'vive_module']))
        run(label+'-cc',[cc,'-std=c11',*flags,'-I',CORE/'runtime',source,ROOT/'surface/tests/modules/observer.c','-o',binary])
        return binary

    save()
    try:
        report['source_state_start'] = state()
        report['git_base'] = report['source_state_start']['commit']
        report['compiler'] = run('cc-version',[cc,'--version']).splitlines()[0]
        report['source_paths'] = [p.relative_to(ROOT).as_posix() for arm in ARMS for p in sorted((HERE/arm).glob('*.vive'))]
        for known in corpus['known']:
            case = next(c for c in cases if c['client']==known['client'] and c['inputs']==[known['input']])
            assert case['expected']==dict(status='returned',words=known['expected'])
        for arm in ARMS:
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
                            observed = json.loads(run(name+'-'+case['id'],[binary,*case['inputs']]))
                            assert observed==case['expected'],(name,case['id'],observed,case['expected'])
                            rows.append(dict(id=case['id'],observed=observed))
                        report['native'][name] = rows
                    save()
        changed = out/'wrong-helper';shutil.copytree(HERE/'core-modular',changed)
        library = changed/'library.vive';text = library.read_text()
        assert text.count('add total n k')==1
        library.write_text(text.replace('add total n k','add total n 2'))
        path = changed/'client1.vive'
        run('wrong-helper-check',[CORE/'.lake/build/bin/vive','check',path])
        case = next(c for c in cases if c['id']=='client1-0')
        modeled = reference('wrong-helper-reference',path,'run',[case])[0]
        binary = native('wrong-helper',path,'run',['-O2'])
        observed = json.loads(run('wrong-helper-observe',[binary,0]))
        assert modeled==dict(inputs=[0],ok=True,words=[0,2],fault=None)
        assert observed==dict(status='returned',words=[0,2]) and observed!=case['expected']
        report['controls'] = [dict(id='changed-helper-addend',admitted=True,detected=True,reference=modeled,native=observed)]
        report['source_state_end'] = state()
        assert report['source_state_start']==report['source_state_end'],'source changed during qualification'
        report.update(status='passed',passed=True,independent_cases=len(cases),
            reference_observations=sum(map(len,report['reference'].values())),
            native_observations=sum(map(len,report['native'].values())),
            limitations=['Visible scalar development tasks; no whole-agent, runtime-performance or deployment-size claim.',
                'Generated Core is never an authored-source denominator; every imported library body is counted later.',
                'Finite reference/native observations do not prove universal equivalence or native correctness.'])
        save();print(f"PASS: {report['reference_observations']} reference / {report['native_observations']} native observations")
        return 0
    except Exception as error:
        report.update(status='failed',error=str(error));save();print('FAIL:',error);return 1


if __name__=='__main__':raise SystemExit(main())
