#!/usr/bin/env python3
"""Qualify frozen export-group oracles through the existing single-export CLI."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core';lake=args.lake.absolute()
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='normal-single-export-group-controls-v1',source_revision=pin,
        core_tools_built_from=built,source_dirty=False,freeze='ffc635ff',normal_group_admission=False,
        commands=[],subjects=[],runs=[],reference_observations=0,native_observations=0,admissions=0)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        result=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=result.returncode,stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row);save();assert result.returncode==0 and not result.stderr,(label,result.stdout,result.stderr)
        return result.stdout
    save()
    try:
        run('compiler-version',['clang-18','--version'])
        base=json.loads((HERE/'cases.json').read_text());modules=json.loads((HERE/'modules/cases.json').read_text())
        scenarios=[('plain',HERE/'program.vive',base['cases']),('modules',HERE/'modules/entry.vive',modules['cases'])]
        for change in modules['changed_bodies']:
            directory=out/('source-'+change['id']);shutil.copytree(HERE/'modules',directory)
            path=directory/change['file'];text=path.read_text();assert text.count(change['before'])==1
            path.write_text(text.replace(change['before'],change['after']))
            scenarios.append((change['id'],directory/'entry.vive',[{k:change[k] for k in ('entry','input','ok','words')}]))
        for scenario,source,cases in scenarios:
            for calls in ('inline','shared'):
                for entry in dict.fromkeys(r['entry'] for r in cases):
                    label=scenario+'-'+calls+'-'+entry;directory=out/label;directory.mkdir()
                    selected=[r for r in cases if r['entry']==entry]
                    api=json.loads(run(label+'-api',[ROOT/'surface/vive','api',source,'--entry',entry]))
                    program=directory/'program.vive';mapping=directory/'program.map.json'
                    assert not run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,
                        '--calls',calls,'--output',program,'--map',mapping])
                    run(label+'-admit',[core/'.lake/build/bin/vive','check',program]);data['admissions']+=1
                    reference=run(label+'-reference',[lake,'env','lean','--run',HERE/'Reference.lean',program,
                        *[r['input'] for r in selected]],cwd=core)
                    observed=[json.loads(line) for line in reference.splitlines()]
                    wanted=[{k:r[k] for k in ('ok','words')} for r in selected];assert observed==wanted
                    data['reference_observations']+=len(selected)
                    c=directory/'generated.c';c.write_text(run(label+'-export',[core/'.lake/build/bin/nativeC',
                        'export',program,'surface_export','vive_export'],emission=True))
                    width=2 if entry=='classify' else 1
                    data['subjects'].append(dict(subject=label,scenario=scenario,calls=calls,entry=entry,api=api,
                        mappings=json.loads(mapping.read_text()),cases=selected,outputs=width))
                    for mode,flags in MODES.items():
                        binary=directory/mode
                        run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(width),
                            '-I',core/'runtime',c,HERE/'observe.c','-o',binary])
                        for row,expected in zip(selected,wanted):
                            actual=json.loads(run(label+'-'+mode+'-'+str(row['input']),[binary,row['input']]))
                            assert actual==expected
                            data['runs'].append(dict(subject=label,mode=mode,input=row['input'],observed=actual))
                            data['native_observations']+=1
                    save()
        assert data['admissions']==16 and data['reference_observations']==76 and data['native_observations']==228
        data['status']='passed';save();print('PASS:16 existing normal single exports,76 Reference/228 native observations; public groups still unavailable')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
