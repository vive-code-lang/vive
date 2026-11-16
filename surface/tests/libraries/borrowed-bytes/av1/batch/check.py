#!/usr/bin/env python3
"""Compare real grouped exports with separate processes and qualified artifacts."""
import argparse
import importlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
AV1=HERE.parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
source_evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.source_evidence')
ENTRIES=['header','via','window','ignore','repeated']
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}


def canonical(text,anchor,provider):
    lines=[]
    for line in text.splitlines():
        if line.startswith('import ') and line.split()[1].endswith('.vive'):
            assert (anchor/line.split(' ',1)[1]).resolve(strict=True)==provider
            line='import $PROVIDER'
        lines.append(line)
    return '\n'.join(lines)+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--qualified-artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    args=parser.parse_args();out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    old=args.qualified_artifacts.resolve();core=ROOT/'core';provider=ROOT/'ports/ffmpeg/av1_obu/header.vive'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        str(AV1.relative_to(ROOT)),'ports/ffmpeg/av1_obu'],cwd=ROOT,text=True).strip()
    prior=source_evidence.expand(json.loads((old/'report.json').read_text()));source_evidence.validate(prior)
    previous={r['subject']:r for r in prior['surface']}
    data=dict(status='running',route='internal-bounded-export-groups-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,normal_admission=False,whole_agent_gate=False,
        freeze='d89d1579',previous_source=prior['source_revision'],commands=[],subjects=[],
        exact_source_api_maps=0,exact_core=0,admissions=0,exact_c=0,native_observations=0,
        previous_runtime_reexecuted=False)
    def norm(value):return str(value).replace(str(out),'$RUNS').replace(str(old),'$QUALIFIED').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def run(label,argv,*,emission=False,code=0):
        actual=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(v) for v in argv],exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==code,(label,actual.stdout,actual.stderr)
        assert not actual.stderr if code==0 else not actual.stdout and actual.stderr
        return actual.stdout if code==0 else actual.stderr
    save()
    try:
        interface=out/'interface.json';interface.write_text(run('declarations',[core/'.lake/build/bin/declarations',provider]))
        for storage in ('ordinary','temporary','lazy'):
            for calls in ('inline','shared'):
                label=storage+'-'+calls;directory=out/label;directory.mkdir()
                separate=directory/'separate';separate.mkdir();group=directory/'group'
                baseline={}
                for entry in ENTRIES:
                    baseline[entry]=json.loads(run(label+'-'+entry+'-separate',[sys.executable,AV1/'emit.py',AV1/'program.vive',
                        '--provider',provider,'--interface',interface,'--entry',entry,'--storage',storage,'--calls',calls,
                        '--output',separate/(entry+'.vive')]))
                argv=[sys.executable,HERE/'emit.py',AV1/'program.vive','--provider',provider,'--interface',interface,
                    '--storage',storage,'--calls',calls,'--output-dir',group]
                receipt=json.loads(run(label+'-group',[*argv,*(v for e in ENTRIES for v in ('--entry',e))]))
                assert receipt==json.loads((group/'manifest.json').read_text())
                assert receipt['status']=='experimental-export-batch' and receipt['normal_admission'] is False
                assert [r['entry'] for r in receipt['entries']]==ENTRIES
                for actual in receipt['entries']:
                    entry=actual['entry'];subject=label+'-'+entry;qualified=old/subject;program=group/(entry+'.vive')
                    assert actual==baseline[entry]=={k:v for k,v in previous[subject].items() if k!='subject'}
                    assert json.loads(program.with_suffix('.map.json').read_text())==actual['mappings']
                    assert program.read_bytes()==(separate/(entry+'.vive')).read_bytes()
                    assert canonical(program.read_text(),group,provider)==canonical((qualified/'program.vive').read_text(),qualified,provider)
                    data['exact_source_api_maps']+=1;data['exact_core']+=1
                    run(subject+'-admit',[core/'.lake/build/bin/vive','check',program]);data['admissions']+=1
                    symbol='vive_window' if entry=='window' else 'vive_source'
                    c=group/(entry+'.c');text=run(subject+'-export',[core/'.lake/build/bin/nativeC','export',program,'surface_export',symbol],emission=True)
                    assert text.encode()==(qualified/'generated.c').read_bytes();c.write_text(text);data['exact_c']+=1
                    data['subjects'].append(dict(subject=subject,exact_source_api_maps=True,exact_rebased_core=True,admitted=True,exact_c=True))
                for mode,flags in MODES.items():
                    binary=group/mode
                    run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS=4','-I',core/'runtime',
                        group/'header.c',AV1/'source-headers.c','-o',binary])
                    assert run(label+'-'+mode,[binary,AV1/'headers.bin'])=='4381 1574 2807\n'
                    data['native_observations']+=4381
        refused=out/'refused';argv=[sys.executable,HERE/'emit.py',AV1/'program.vive','--provider',provider,
            '--interface',interface,'--storage','ordinary','--calls','inline','--output-dir',refused]
        rejection=json.loads(run('unknown-last',[*argv,'--entry','header','--entry','missing'],code=2))
        assert rejection['diagnostic']['code']=='S_BATCH' and not refused.exists()
        refused.mkdir();marker=refused/'existing';marker.write_text('preserve')
        rejection=json.loads(run('existing-output',[*argv,'--entry','header'],code=2))
        assert rejection['diagnostic']['code']=='S_BATCH' and marker.read_text()=='preserve' and list(refused.iterdir())==[marker]
        assert all(data[k]==30 for k in ('exact_source_api_maps','exact_core','admissions','exact_c'))
        assert data['native_observations']==78858
        data['status']='passed';save();print('PASS:30 exact separate/group/qualified clients,30 admissions/C exports,78858 native header observations; normal bytes closed')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
