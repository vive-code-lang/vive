#!/usr/bin/env python3
"""Qualify pure grouped exports through frozen oracles and old single exports."""
import argparse
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
evidence=importlib.import_module('surface.tests.export-groups.evidence')
MODES=importlib.import_module('surface.tests.export-groups.baseline').MODES


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--baseline-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--mode',choices=('candidate','normal'),default='candidate')
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    old=args.baseline_artifacts.resolve();prior=json.loads((old/'report.json').read_text());evidence.validate_baseline(prior)
    previous={r['subject']:r for r in prior['subjects']};core=ROOT/'core';lake=args.lake.absolute()
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler','surface/tools',
        str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='pure-export-group-flow-v1',mode=args.mode,source_revision=pin,
        core_tools_built_from=built,source_dirty=False,freeze='ffc635ff',baseline_source=prior['source_revision'],
        normal_group_admission=args.mode=='normal',normal_byte_admission=False,whole_agent_gate=False,
        commands=[],groups=[],subjects=[],runs=[],admissions=0,exact_core=0,exact_c=0,
        reference_observations=0,native_observations=0)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(old),'$BASELINE').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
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
        modules=json.loads((HERE/'modules/cases.json').read_text())
        scenarios=[('plain',HERE/'program.vive',json.loads((HERE/'cases.json').read_text())['cases']),
            ('modules',HERE/'modules/entry.vive',modules['cases'])]
        for change in modules['changed_bodies']:
            directory=out/('source-'+change['id']);shutil.copytree(HERE/'modules',directory)
            path=directory/change['file'];text=path.read_text();assert text.count(change['before'])==1
            path.write_text(text.replace(change['before'],change['after']))
            scenarios.append((change['id'],directory/'entry.vive',[{k:change[k] for k in ('entry','input','ok','words')}]))
        for scenario,source,cases in scenarios:
            for calls in ('inline','shared'):
                label=scenario+'-'+calls;entries=list(dict.fromkeys(r['entry'] for r in cases));group=out/label
                argv=([sys.executable,ROOT/'surface/tools/export_groups.py'] if args.mode=='candidate' else
                    [ROOT/'surface/vive','emit-core-exports'])
                reply=json.loads(run(label+'-emit',[*argv,source,'--calls',calls,'--output-dir',group,
                    *(v for e in entries for v in ('--entry',e))]))
                manifest=json.loads((group/'manifest.json').read_text())
                inspection=json.loads(run(label+'-inspect',[ROOT/'surface/vive','edit','inspect',source,'--entry',entries[0]]))
                assert reply['status']==manifest['status']=='emitted-core-exports'
                assert reply['core_admission']==manifest['core_admission']=='not-run'
                assert reply['revision']==manifest['revision']==inspection['revision']
                assert reply['entries']==[e['entry'] for e in manifest['entries']]==entries
                data['groups'].append(dict(group=label,reply=json.loads(norm(json.dumps(reply))),manifest=manifest,
                    independent_revision=inspection['revision']))
                for product in manifest['entries']:
                    entry=product['entry'];subject=label+'-'+entry;selected=[r for r in cases if r['entry']==entry]
                    program=group/product['core'];mapping=json.loads((group/product['source_map']).read_text())
                    assert product['api']==previous[subject]['api'] and mapping==previous[subject]['mappings']
                    assert program.read_bytes()==(old/subject/'program.vive').read_bytes();data['exact_core']+=1
                    run(subject+'-admit',[core/'.lake/build/bin/vive','check',program]);data['admissions']+=1
                    reference=run(subject+'-reference',[lake,'env','lean','--run',HERE/'Reference.lean',program,
                        *[r['input'] for r in selected]],cwd=core)
                    wanted=[{k:r[k] for k in ('ok','words')} for r in selected]
                    assert [json.loads(l) for l in reference.splitlines()]==wanted
                    data['reference_observations']+=len(selected)
                    c=group/(entry+'.c');text=run(subject+'-export',[core/'.lake/build/bin/nativeC','export',program,
                        'surface_export','vive_export'],emission=True)
                    assert text.encode()==(old/subject/'generated.c').read_bytes();c.write_text(text);data['exact_c']+=1
                    width=previous[subject]['outputs']
                    data['subjects'].append(dict(subject=subject,exact_api_map=True,exact_core=True,exact_c=True,admitted=True))
                    for mode,flags in MODES.items():
                        binary=group/(entry+'-'+mode)
                        run(subject+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(width),
                            '-I',core/'runtime',c,HERE/'observe.c','-o',binary])
                        for row,expected in zip(selected,wanted):
                            actual=json.loads(run(subject+'-'+mode+'-'+str(row['input']),[binary,row['input']]))
                            assert actual==expected
                            data['runs'].append(dict(subject=subject,mode=mode,input=row['input'],observed=actual))
                            data['native_observations']+=1
                    save()
        assert all(data[k]==16 for k in ('admissions','exact_core','exact_c')) and len(data['groups'])==8
        assert data['reference_observations']==76 and data['native_observations']==228
        data['status']='passed';save();print('PASS:8 groups,16 exact original Core/C/API/map products,76 Reference/228 native observations; '+args.mode)
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
