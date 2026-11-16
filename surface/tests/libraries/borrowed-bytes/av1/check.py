#!/usr/bin/env python3
"""Real internal Surface byte emission through Core, Reference and native C."""
import argparse
import importlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON
base=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.baseline')
tape=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.tape')


def source_case(row,entry):
    if entry=='window':return row
    words=([0,row['words'][0]] if row['ok'] else [1,0]) if entry=='ignore' else (
        [1,*row['words']] if row['ok'] else [0,0,0,0])
    return dict(bytes=row['bytes'],inputs=[],ok=True,words=words)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core';native=core/'.lake/build/bin/nativeC';lake=args.lake.absolute()
    provider=ROOT/'ports/ffmpeg/av1_obu/header.vive'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(HERE.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    frozen=json.loads((HERE/'header-cases.json').read_text())
    original=tape.decode((HERE/'headers.bin').read_bytes())
    literals=[dict(bytes=list(bytes.fromhex(c['hex'])),ok=c['ok'],words=c.get('words',[])) for c in frozen['headers']]
    windows=[dict(bytes=list(bytes.fromhex(c['hex'])),inputs=[c['first'],c['end']],ok=not c.get('trap',False),words=c.get('words',[])) for c in frozen['windows']]
    source=(HERE/'program.vive').read_text()
    data=dict(status='running',route='internal-surface-byte-calls-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,core_tools_built_from=built,
        source_dirty=False,oracle_freeze='65255482',normal_admission=False,commands=[],surface=[],runs=[],
        reference_observations=0,native_observations=0,
        scope='Internal synchronous read-only bytes and named scalar outcomes only. Original frozen oracle, actual Core admission and independent Reference/native observers. Normal loader remains closed; no packet-loop, native-proof, whole-agent-token or deployment claim.')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False,code=0):
        try:
            actual=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],outcome='timeout'));save();raise
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==code,(label,actual.stdout,actual.stderr)
        assert not actual.stderr if code==0 else not actual.stdout and actual.stderr
        return actual.stdout if code==0 else actual.stderr
    save()
    try:
        run('compiler-version',['clang-18','--version'])
        interface=out/'interface.json'
        interface.write_text(run('declarations',[core/'.lake/build/bin/declarations',provider]))
        for name,path,diagnostic in [('normal-closed',HERE/'program.vive','S_SYNTAX'),
                ('normal-root-closed',out/'normal-root.vive','S_RESOURCE')]:
            if name=='normal-root-closed':path.write_text(source[:source.index('pub window(')])
            reply=json.loads(run(name,[ROOT/'surface/vive','check',path,'--core-library',provider,
                '--core-query','compiled','--lake',lake],code=2))
            assert reply['diagnostic']['code']==diagnostic
        extra=bytearray(struct.pack('<I',len(literals)))
        for row in literals:extra+=struct.pack('<5I',len(row['bytes']),int(row['ok']),*(row['words'] if row['ok'] else [0,0,0]))+bytes(row['bytes'])
        (out/'literals.bin').write_bytes(extra)
        for storage in ('ordinary','temporary','lazy'):
            for strategy in ('inline','shared'):
                for entry in ('header','via','window','ignore','repeated'):
                    label=storage+'-'+strategy+'-'+entry;directory=out/label;directory.mkdir()
                    program=directory/'program.vive'
                    receipt=json.loads(run(label+'-emit',[sys.executable,HERE/'emit.py',HERE/'program.vive',
                        '--provider',provider,'--interface',interface,'--entry',entry,'--storage',storage,'--calls',strategy,'--output',program]))
                    assert receipt['status']=='experimental-byte-view-emission' and receipt['normal_admission'] is False
                    assert receipt['source']==source and receipt['mappings']==json.loads(program.with_suffix('.map.json').read_text())
                    data['surface'].append(dict(subject=label,**receipt))
                    rows=(original+literals if entry=='header' else windows if entry=='window' else literals)
                    selected=[source_case(row,entry) for row in rows]
                    cases=directory/'cases.json';cases.write_text(json.dumps(selected))
                    run(label+'-check',[core/'.lake/build/bin/vive','check',program])
                    observed=json.loads(run(label+'-reference',[lake,'env','lean','--run',HERE/'Reference.lean',program,'surface_export',cases],cwd=core))
                    wanted=dict(cases=len(rows),accepted=sum(r['ok'] for r in selected),refused=sum(not r['ok'] for r in selected),unchanged_memory=len(rows),allocations=0)
                    assert observed==wanted
                    data['runs'].append(dict(subject=label,receiver='reference',observed=observed))
                    data['reference_observations']+=len(rows)
                    c=directory/'generated.c';symbol='vive_window' if entry=='window' else 'vive_source'
                    c.write_text(run(label+'-export',[native,'export',program,'surface_export',symbol],emission=True))
                    for mode,flags in base.MODES.items():
                        binary=directory/mode
                        observer='windows.c' if entry=='window' else 'source-headers.c'
                        run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUTS='+str(receipt['outputs']),
                            '-I',core/'runtime',c,HERE/observer,'-o',binary])
                        if entry=='window':
                            for placement in ('left','right'):
                                for row,case in zip(selected,frozen['windows']):
                                    observed=json.loads(run(label+'-'+mode+'-'+placement+'-'+case['id'],
                                        [binary,case['hex'],str(case['first']),str(case['end']),placement]))
                                    assert observed==dict(ok=row['ok'],words=row['words'])
                                    data['runs'].append(dict(subject=label,receiver='native',mode=mode,placement=placement,case=case['id'],observed=observed))
                                    data['native_observations']+=1
                        else:
                            suites=([('original',HERE/'headers.bin',original)] if entry=='header' else [])+[('literals',out/'literals.bin',literals)]
                            for suite,path,taped in suites:
                                observed=list(map(int,run(label+'-'+mode+'-'+suite,[binary,path]).split()))
                                assert observed==[len(taped),sum(r['ok'] for r in taped),sum(not r['ok'] for r in taped)]
                                data['runs'].append(dict(subject=label,receiver='native',mode=mode,suite=suite,observed=observed))
                                data['native_observations']+=len(taped)
                        save()
        assert data['reference_observations']==26934 and data['native_observations']==81018
        data['status']='passed';save()
        print('PASS:26934 Reference/81018 native internal Surface byte observations;432 guarded window calls included')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
