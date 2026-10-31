#!/usr/bin/env python3
"""Actual Core baseline over original AV1 expectations, before Surface byte calls."""
import argparse
import importlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT))
tape=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.tape')
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':[
    '-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}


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
    assert not subprocess.check_output(['git','status','--porcelain','--','core',str(HERE.relative_to(ROOT)),str(provider.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    original=tape.decode((HERE/'headers.bin').read_bytes())
    assert tape.summary(original)==dict(cases=4381,unique_headers=1886,accepted=1574,refused=2807,accepted_span_beyond_input=1142)
    frozen=json.loads((HERE/'header-cases.json').read_text())
    literals=[dict(bytes=list(bytes.fromhex(c['hex'])),inputs=[],ok=c['ok'],words=c.get('words',[])) for c in frozen['headers']]
    windows=[dict(bytes=list(bytes.fromhex(c['hex'])),inputs=[c['first'],c['end']],ok=not c.get('trap',False),words=c.get('words',[])) for c in frozen['windows']]
    data=dict(status='running',route='av1-core-byte-baseline-v1',source_revision=pin,core_tools_built_from=built,
        source_dirty=False,oracle_freeze='65255482',surface_admitted=False,commands=[],runs=[],
        reference_observations=0,native_observations=0,tape=tape.summary(original),
        scope='Core baseline only, original header tape and literal/window controls. No Surface byte implementation, packet-loop parity, architecture/timing claim or native proof.')
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        try:
            actual=subprocess.run(list(map(str,argv)),cwd=cwd,text=True,capture_output=True,timeout=180,
                env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired:
            data['commands'].append(dict(label=label,argv=[norm(s) for s in argv],outcome='timeout'));save();raise
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        run('compiler-version',['clang-18','--version'])
        run('declarations',[core/'.lake/build/bin/declarations',provider])
        run('window-admission',[core/'.lake/build/bin/vive','check',HERE/'window-control.vive'])
        for name,rows,source,entry in [('original',original,provider,'av1_sized_obu_header'),
                ('literals',literals,provider,'av1_sized_obu_header'),('windows',windows,HERE/'window-control.vive','window')]:
            casefile=out/(name+'.json')
            casefile.write_text(json.dumps([dict(inputs=[],**row) if 'inputs' not in row else row for row in rows]))
            observed=json.loads(run(name+'-reference',[lake,'env','lean','--run',HERE/'Reference.lean',source,entry,casefile],cwd=core))
            wanted=dict(cases=len(rows),accepted=sum(c['ok'] for c in rows),refused=sum(not c['ok'] for c in rows),
                unchanged_memory=len(rows),allocations=0)
            assert observed==wanted
            data['runs'].append(dict(receiver='reference',suite=name,observed=observed))
            data['reference_observations']+=len(rows)
        portable=out/'portable';portable.mkdir()
        run('export-header',[native,'export-many',provider,portable,'av1_sized_obu_header','vive_av1_sized_obu_header',
            '--value-root','vive_av1_sized_obu_header'])
        (portable/'value-results').mkdir()
        shutil.copyfile(portable/'vive_av1_sized_obu_header.h',portable/'value-results/vive_av1_sized_obu_header.h')
        extra=bytearray(struct.pack('<I',len(literals)))
        for row in literals:
            extra+=struct.pack('<5I',len(row['bytes']),int(row['ok']),*(row['words'] if row['ok'] else [0,0,0]))+bytes(row['bytes'])
        (out/'literals.bin').write_bytes(extra)
        window_c=out/'window.c';window_c.write_text(run('export-window',
            [native,'export',HERE/'window-control.vive','window','vive_window'],emission=True))
        for mode,flags in MODES.items():
            binary=out/('headers-'+mode)
            run(mode+'-header-build',['clang-18','-std=c11',*flags,'-I',core/'runtime','-I',portable,
                portable/'vive_av1_sized_obu_header.c',HERE/'headers.c','-o',binary])
            for name,path,rows in [('original',HERE/'headers.bin',original),('literals',out/'literals.bin',literals)]:
                observed=list(map(int,run(mode+'-'+name,[binary,path]).split()))
                assert observed==[len(rows),sum(c['ok'] for c in rows),sum(not c['ok'] for c in rows)]
                data['runs'].append(dict(receiver='native',suite=name,mode=mode,observed=observed))
                data['native_observations']+=len(rows)
            binary=out/('windows-'+mode)
            run(mode+'-window-build',['clang-18','-std=c11',*flags,'-I',core/'runtime',window_c,HERE/'windows.c','-o',binary])
            for placement in ('left','right'):
                for row,case in zip(windows,frozen['windows']):
                    observed=json.loads(run(mode+'-'+placement+'-'+case['id'],
                        [binary,case['hex'],str(case['first']),str(case['end']),placement]))
                    assert observed==dict(ok=row['ok'],words=row['words'])
                    data['runs'].append(dict(receiver='native',suite='windows',mode=mode,placement=placement,
                        case=case['id'],observed=observed))
                    data['native_observations']+=1
        assert data['reference_observations']==4417 and data['native_observations']==13287
        data['status']='passed';save()
        print('PASS:4417 Reference/13287 native Core baseline observations;72 guarded window observations included')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
