#!/usr/bin/env python3
"""Actual structured-word Source/Core/Reference/native gate over frozen literals."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
CORE = ROOT / 'core'
MODES = {'O0':['-O0'], 'O2':['-O2'], 'sanitized':[
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def expected(case):
    return dict(inputs=case['inputs'], ok=not case.get('trap', False), words=case.get('words', []), fault=None)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    p.add_argument('--artifacts', type=Path, required=True)
    args = p.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    pin = subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git','rev-parse',args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        'surface/tools',str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    cases = json.loads((HERE/'cases.json').read_text())['cases']
    assert len(cases) == 25
    data = dict(status='running', source_revision=pin, storage_compiler_revision=LAST_PYTHON, core_tools_built_from=built, source_dirty=False,
        route='internal-structured-word-calls-v1', oracle_freeze='58534d0b', commands=[], surface=[], runs=[],
        reference_observations=0, native_observations=0,
        scope='Internal word-only named outcomes; actual Core and separate Reference/native execution. Normal admission remains closed. No byte views, new foreign authority, general proof, task-token or deployment result.')
    def norm(value):
        return str(value).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp'
        temporary.write_text(json.dumps(data,indent=2)+'\n')
        temporary.replace(out/'report.json')
    def run(label, argv, *, cwd=ROOT, code=0, emission=False):
        try:
            actual = subprocess.run(list(map(str,argv)), cwd=cwd, capture_output=True, text=True, timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            data['commands'].append(dict(label=label,argv=[norm(x) for x in argv],outcome='timeout'))
            save()
            raise
        row=dict(label=label,argv=[norm(x) for x in argv],cwd=norm(cwd),exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row)
        save()
        assert actual.returncode == code,(label,actual.stdout,actual.stderr)
        assert (not actual.stderr) if code == 0 else (not actual.stdout and actual.stderr)
        return actual.stdout if code == 0 else actual.stderr
    save()
    try:
        run('compiler-version',['clang-18','--version'])
        run('lean-version',[lake,'env','lean','--version'],cwd=CORE)
        interface=out/'interface.json'
        interface.write_text(run('declarations',[CORE/'.lake/build/bin/declarations',HERE/'provider.vive']))
        diagnostic=json.loads(run('normal-closed',[ROOT/'surface/vive','check',HERE/'program.vive',
            '--core-library',HERE/'provider.vive','--core-query','compiled','--lake',lake],code=2))['diagnostic']
        assert diagnostic['code'] == 'S_LIBRARY'
        entries = list(dict.fromkeys(c['entry'] for c in cases))
        subjects=[(storage,strategy,entry) for storage in ('ordinary','temporary','lazy')
                  for strategy in ('inline','shared') for entry in entries]
        subjects.append(('manual','core','direct'))
        for storage,strategy,entry in subjects:
            selected=[c for c in cases if c['entry']==entry]
            label=storage+'-'+strategy+'-'+entry
            directory=out/label
            directory.mkdir()
            program=directory/'program.vive'
            if strategy == 'core':
                relative=os.path.relpath(HERE/'provider.vive',directory)
                program.write_text((HERE/'control.vive').read_text().replace('import provider.vive','import '+relative))
                procedure='observe'
                width,arity=4,2
            else:
                receipt=json.loads(run(label+'-emit',[sys.executable,HERE/'emit.py',HERE/'program.vive',
                    '--provider',HERE/'provider.vive','--interface',interface,'--entry',entry,
                    '--calls',strategy,'--storage',storage,'--output',program]))
                assert receipt['status']=='experimental-structured-word-emission' and receipt['public_admission'] is False
                assert receipt['source']==(HERE/'program.vive').read_text()
                assert receipt['mappings']==json.loads(program.with_suffix('.map.json').read_text())
                data['surface'].append(dict(subject=label,**receipt))
                width,arity=receipt['outputs'],receipt['inputs']
                procedure='surface_export'
            run(label+'-check',[CORE/'.lake/build/bin/vive','check',program])
            observed=[json.loads(line) for line in run(label+'-reference',[lake,'env','lean','--run',
                ROOT/'surface/tests/results/Reference.lean',program,procedure,
                *(','.join(map(str,c['inputs'])) for c in selected)],cwd=CORE).splitlines()]
            assert observed==[expected(c) for c in selected],(label,observed)
            data['runs'].append(dict(receiver='reference',subject=label,cases=selected,observed=observed))
            data['reference_observations']+=len(selected)
            c=directory/'generated.c'
            c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',program,procedure,'vive_outcome'],emission=True))
            for mode,flags in MODES.items():
                binary=directory/mode
                run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DINPUTS='+str(arity),'-DOUTPUTS='+str(width),
                    '-I',CORE/'runtime',c,HERE/'observer.c','-o',binary])
                observed=[]
                for index,case in enumerate(selected):
                    row=json.loads(run(label+'-'+mode+'-'+str(index),[binary,*case['inputs']]))
                    assert row==expected(case),(label,mode,case,row)
                    observed.append(row)
                data['runs'].append(dict(receiver='native',subject=label,mode=mode,cases=selected,observed=observed))
                data['native_observations']+=len(selected)
                save()
        assert data['reference_observations']==160 and data['native_observations']==480
        data['status']='passed'
        save()
        print('PASS:160 Reference /480 native observations, all storage/call forms and manual Core')
    except BaseException:
        data['status']='failed'
        save()
        raise


if __name__ == '__main__':
    main()
