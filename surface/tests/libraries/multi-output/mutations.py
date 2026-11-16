#!/usr/bin/env python3
"""Admitted wrong structured-call programs must fail the unchanged literal oracle."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.provider_transfers import OutcomeTransfer
from surface.tests.native import Provider, check, export
import importlib
gate = importlib.import_module('surface.tests.libraries.multi-output.check')

MUTANTS = {
    'swap-second-and-third-fields': ('direct', [8, 1]),
    'map-Core-refusal-to-source-Ok': ('direct', [0, 0]),
    'skip-ignored-third-field-guard': ('ignore', [9, 1]),
    'reuse-first-call-outputs-on-refusal': ('repeated', [8]),
}


def mutate(text, kind):
    """Alter only checked word operations; let actual Core re-admit each result."""
    rows = text.splitlines()
    calls = [OutcomeTransfer.locate(rows, i) for i, row in enumerate(rows)
             if row.strip().startswith('call triple ')]
    first = calls[0]
    fields = [rows[i].split()[1] for i in first.snapshots]
    tag = rows[first.tag].split()[1]
    if kind == 'swap-second-and-third-fields':
        a, b = first.snapshots[1:]
        left, right = rows[a].split(), rows[b].split()
        rows[a] = f'  set {left[1]} {right[2]}'
        rows[b] = f'  set {right[1]} {left[2]}'
    elif kind == 'map-Core-refusal-to-source-Ok':
        i = rows.index(f'  set {tag} 0', first.refusal, first.refusal_end)
        rows[i] = f'  set {tag} 1'
    elif kind == 'skip-ignored-third-field-guard':
        i = next(i for i in range(first.success, first.refusal) if rows[i].startswith(f'  le {fields[2]} 10 else '))
        rows.pop(i)
    else:
        assert kind == 'reuse-first-call-outputs-on-refusal'
        first, second = calls
        for before, after in zip([first.tag, *first.snapshots], [second.tag, *second.snapshots]):
            source, dest = rows[before].split()[1], rows[after].split()[1]
            i = rows.index(f'  set {dest} 0', second.refusal, second.refusal_end)
            rows[i] = f'  set {dest} {source}'
    result='\n'.join(rows)+'\n'
    assert result!=text
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve(); out.mkdir(parents=True,exist_ok=False)
    lake=args.lake.absolute(); core=ROOT/'core'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    source=(HERE/'program.vive').read_text()
    cases=json.loads((HERE/'cases.json').read_text())['cases']
    data=dict(status='running',route='admitted-structured-word-mutations-v1',source_revision=pin,
        core_tools_built_from=built,source_dirty=False,oracle_freeze='58534d0b',commands=[],programs=[],runs=[],
        reference_observations=0,native_observations=0,public_admission=False)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        actual=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        interface=json.loads(run('declarations',[core/'.lake/build/bin/declarations',HERE/'provider.vive']))
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for kind,(entry,inputs) in MUTANTS.items():
                    label=storage+'-'+strategy+'-'+kind
                    directory=out/label;directory.mkdir()
                    provider=Provider(HERE/'provider.vive',interface,directory,experimental_word_outcomes=True)
                    checked=check(source,provider)
                    options=dict(temporary_outputs=storage!='ordinary',lazy_locals=storage=='lazy')
                    text,mappings=export(checked, entry, calls=strategy, **options)
                    changed=mutate(text,kind)
                    program=directory/'program.vive';program.write_text(changed)
                    data['programs'].append(dict(subject=label,mutation=kind,entry=entry,storage=storage,
                        strategy=strategy,source=source,ordinary_core=text,mutated_core=changed,mappings=mappings))
                    case=next(c for c in cases if c['entry']==entry and c['inputs']==inputs)
                    intended=gate.expected(case)
                    run(label+'-check',[core/'.lake/build/bin/vive','check',program])
                    observed=json.loads(run(label+'-reference',[lake,'env','lean','--run',
                        ROOT/'surface/tests/results/Reference.lean',program,'surface_export',','.join(map(str,inputs))],cwd=core))
                    assert observed!=intended,(label,'mutant escaped oracle')
                    data['runs'].append(dict(subject=label,receiver='reference',case=case,intended=intended,observed=observed,detected=True))
                    data['reference_observations']+=1
                    c=directory/'generated.c'
                    c.write_text(run(label+'-export',[core/'.lake/build/bin/nativeC','export',program,'surface_export','vive_outcome'],emission=True))
                    for mode,flags in gate.MODES.items():
                        binary=directory/mode
                        run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DINPUTS='+str(len(inputs)),
                            '-DOUTPUTS='+str(checked.functions[entry]['result_width']),'-I',core/'runtime',c,HERE/'observer.c','-o',binary])
                        actual=json.loads(run(label+'-'+mode,[binary,*inputs]))
                        assert actual==observed and actual!=intended
                        data['runs'].append(dict(subject=label,receiver='native',mode=mode,case=case,intended=intended,observed=actual,detected=True))
                        data['native_observations']+=1
        assert data['reference_observations']==24 and data['native_observations']==72
        data['status']='passed';save()
        print('PASS:24 Reference/72 native admitted mutations detected')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
