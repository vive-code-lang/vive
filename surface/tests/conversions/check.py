#!/usr/bin/env python3
"""Literal conversion histories through public Surface, Core and native execution."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MODES = {'O0':['-O0'], 'O2':['-O2'], 'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}
SENTINEL = 18446744073709551598


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', required=True, type=Path)
    p.add_argument('--core-tools-built-from', required=True)
    args = p.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    pin = subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert pin == subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    cases = json.loads((HERE/'cases.json').read_text())['cases']
    assert len(cases) == 29
    report = dict(status='running', source_revision=pin, core_tools_built_from=pin,
                  oracle_freeze='e1bb6ae1', working_changes=[], commands=[], entries=[], native_observations=0, reference_observations=0,
                  limits='Finite scalar conversions only; command elapsed times include process startup. Instrumented fixture sizes are not deployment sizes. Provider/resource histories require the separate failure-scope receivers.')
    def save(): (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def norm(s): return s.replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def run(label, argv, emitted=False):
        start = time.perf_counter()
        result = subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(str(a)) for a in argv],exit_code=result.returncode,stderr=norm(result.stderr),elapsed_seconds=time.perf_counter()-start)
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if emitted else dict(stdout=norm(result.stdout)))
        report['commands'].append(row);save()
        assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    try:
        run('clang-version',['clang-18','--version'])
        for strategy in ('inline','shared'):
            for entry in sorted({c['entry'] for c in cases}):
                selected=[c for c in cases if c['entry']==entry]
                directory=out/strategy/entry;directory.mkdir(parents=True)
                source=directory/'emitted.vive'
                label=strategy+'-'+entry
                run(label+'-emit',[ROOT/'surface/vive','emit-core-export',HERE/'program.vive','--entry',entry,'--calls',strategy,'--output',source])
                run(label+'-admit',[ROOT/'core/.lake/build/bin/vive','check',source])
                generated=run(label+'-export',[ROOT/'core/.lake/build/bin/nativeC','export',source,'surface_export','vive_observe'],emitted=True)
                (directory/'generated.c').write_text(generated)
                for i,case in enumerate(selected):
                    actual=json.loads(run(label+'-reference-'+str(i),[ROOT/'core/.lake/build/bin/nativeC','reference',source,'surface_export',*case['inputs']]))
                    wanted={'status':'err','result':None} if case['value'] is None else {'status':'ok','result':case['value']}
                    assert actual==wanted,(label,case,actual)
                    report['reference_observations']+=1
                host=['#include <stdio.h>','#include "generated.c"','int main(void) {','uint64_t value; bool ok;']
                for case in selected:
                    inputs=', '.join('UINT64_C('+str(v)+')' for v in case['inputs'])
                    host += [f'value=UINT64_C({SENTINEL});',f'ok=vive_observe({inputs}, &value);',
                             'printf("%u %llu\\n", (unsigned)ok, (unsigned long long)value);']
                host += ['return 0;','}'];(directory/'host.c').write_text('\n'.join(host)+'\n')
                sizes={}
                for mode,flags in MODES.items():
                    binary=directory/mode
                    run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-I',ROOT/'core/runtime',directory/'host.c','-o',binary])
                    actual=[tuple(map(int,line.split())) for line in run(label+'-'+mode+'-run',[binary]).splitlines()]
                    wanted=[(0,SENTINEL) if c['value'] is None else (1,c['value']) for c in selected]
                    assert actual==wanted,(label,mode,actual,wanted)
                    report['native_observations']+=len(selected)
                    sections=run(label+'-'+mode+'-size',['size','-A',binary])
                    text=next(int(line.split()[1]) for line in sections.splitlines() if line.startswith('.text '))
                    sizes[mode]=dict(file_bytes=binary.stat().st_size,text_bytes=text)
                report['entries'].append(dict(strategy=strategy,entry=entry,core_bytes=source.stat().st_size,c_bytes=len(generated.encode()),sizes=sizes))
                save()
        assert report['reference_observations']==58 and report['native_observations']==174
        report['status']='passed';save();print('PASS: 58 Reference and 174 native conversion observations')
    except BaseException:
        report['status']='failed';save();raise


if __name__=='__main__':main()
