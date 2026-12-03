#!/usr/bin/env python3
"""Build matched instrumented Core/Source AV1 archives without editing the port."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
AV1=HERE.parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
from benchmarks.inputs import provenance


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts',type=Path,required=True)
    p.add_argument('--core-tools-built-from',required=True)
    args=p.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',str(AV1.relative_to(ROOT))],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='surface-core-packet-library-preflight-v1',source_revision=pin,
        applications=provenance(['ffmpeg']),
        core_tools_built_from=built,source_dirty=False,normal_admission=False,commands=[],headers=[],surface=None,
        packet_execution=False)
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,emission=False):
        actual=subprocess.run(list(map(str,argv)),cwd=ROOT,text=True,capture_output=True,timeout=180,
            env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        row=dict(label=label,argv=[norm(s) for s in argv],exit_code=actual.returncode,stderr=norm(actual.stderr))
        row.update(stdout_bytes=len(actual.stdout.encode())) if emission else row.update(stdout=norm(actual.stdout))
        data['commands'].append(row);save()
        assert actual.returncode==0 and not actual.stderr,(label,actual.stdout,actual.stderr)
        return actual.stdout
    save()
    try:
        baseline=out/'baseline'
        run('build-baseline',[sys.executable,ROOT/'ports/ffmpeg/av1_obu/build.py',baseline,'--cc','clang-18','--no-local-exports'])
        for profile in ('core','surface'):shutil.copytree(baseline,out/profile)
        interface=out/'interface.json'
        provider=ROOT/'ports/ffmpeg/av1_obu/header.vive'
        interface.write_text(run('declarations',[core/'.lake/build/bin/declarations',provider]))
        generated=out/'generated';generated.mkdir()
        program=generated/'program.vive'
        data['surface']=json.loads(run('emit-source',[sys.executable,AV1/'emit.py',AV1/'program.vive','--provider',provider,
            '--interface',interface,'--entry','header','--calls','inline','--output',program]))
        assert data['surface']['normal_admission'] is False and data['surface']['api']['profile']=='scalar-0-internal-byte-views'
        run('source-admission',[core/'.lake/build/bin/vive','check',program])
        c=generated/'surface.c';c.write_text(run('export-source',[core/'.lake/build/bin/nativeC','export',program,
            'surface_export','vive_surface_header'],True))
        for profile in ('core','surface'):
            directory=out/profile
            obj=directory/'av1_sized_obu_header.o'
            compiler=['clang-18','-std=c11','-O2','-fPIC','-I',core/'runtime','-I',directory]
            if profile=='core':
                run('core-header',[*compiler,'-Dvive_av1_sized_obu_header=vive_av1_sized_obu_header_core','-c',
                    directory/'av1_sized_obu_header.c','-o',obj])
            else:run('surface-header',[*compiler,'-c',c,'-o',obj])
            bridge=directory/'packet_bridge.o'
            flags=['-DVIVE_SURFACE_PACKET'] if profile=='surface' else []
            run(profile+'-bridge',[*compiler,*flags,'-c',HERE/'bridge.c','-o',bridge])
            run(profile+'-archive',['ar','rcs',directory/'libvive_av1_obu.a',obj,bridge])
            caller=directory/'original_headers.o'
            run(profile+'-caller',[*compiler,'-Dmain=packet_original_main','-c',AV1/'headers.c','-o',caller])
            binary=directory/'headers'
            run(profile+'-link',[*compiler,caller,HERE/'driver.c',directory/'libvive_av1_obu.a','-o',binary])
            lines=run(profile+'-headers',[binary,AV1/'headers.bin']).splitlines()
            assert lines[0]=='4381 1574 2807'
            stats=json.loads(lines[1]);assert stats==dict(calls=4381,accepted=1574,traps=0,violations=0)
            data['headers'].append(dict(profile=profile,cases=4381,accepted=1574,refused=2807,stats=stats))
        data['status']='passed';save();print('PASS:two matched AV1 archives;4381 original header cases each; packet execution still pending')
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
