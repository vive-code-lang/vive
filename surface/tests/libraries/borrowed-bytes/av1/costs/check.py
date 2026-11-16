#!/usr/bin/env python3
"""Qualify and measure matched uninstrumented AV1 Header pointer exports."""
import argparse
import importlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys

HERE=Path(__file__).resolve().parent
AV1=HERE.parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
from surface.tests.fixtures.storage_replay import LAST_PYTHON, compiler_snapshot
measurement=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.measurement')
tape=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.tape')
MODES={'O0':['-O0'],'O2':['-O2'],'Oz':['-Oz'],
    'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all']}
SUBJECTS=['core']+[s+'-'+c for s in ('ordinary','temporary','lazy') for c in ('inline','shared')]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',type=Path,required=True)
    parser.add_argument('--core-tools-built-from',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    args=parser.parse_args()
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    core=ROOT/'core';native=core/'.lake/build/bin/nativeC';lake=args.lake.absolute()
    provider=ROOT/'ports/ffmpeg/av1_obu/header.vive'
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,pin,'--','core'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','status','--porcelain','--','core','surface/compiler',
        str(AV1.relative_to(ROOT)),'ports/ffmpeg/av1_obu'],cwd=ROOT,text=True).strip()
    data=dict(status='running',route='matched-av1-header-costs-v1',source_revision=pin, storage_compiler_revision=LAST_PYTHON,
        core_tools_built_from=built,source_dirty=False,control_freeze='4725452c',guard_freeze='2c047996',
        normal_admission=False,whole_agent_gate=False,application_comparison=False,
        commands=[],subjects=[],artifacts=[],runtime=[],compiler_runs=[],tokens={},
        reference_observations=0,native_observations=0,qualification_complete=False,
        machine=dict(platform=platform.platform(),cpu_count=os.cpu_count(),
            affinity=sorted(os.sched_getaffinity(0)),cpu_model=next((l.split(':',1)[1].strip()
                for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),'unknown')))
    def norm(s):return str(s).replace(str(out),'$RUNS').replace(str(lake),'$LAKE').replace(str(ROOT),'$VIVE_ROOT')
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(out/'report.json')
    def run(label,argv,*,cwd=ROOT,emission=False):
        result,stdout,stderr=measurement.measured(argv,out/('command-'+str(len(data['commands']))),cwd=cwd)
        row=dict(label=label,argv=[norm(s) for s in argv],cwd=norm(cwd),**result,stderr=norm(stderr))
        row.update(stdout_bytes=len(stdout.encode())) if emission else row.update(stdout=norm(stdout))
        data['commands'].append(row);save()
        assert result['exit_code']==0 and 'outcome' not in result and not stderr,(label,stdout,stderr)
        return stdout
    def emit(label,directory,selected_provider,interface,compiler):
        program=directory/'program.vive'
        if label=='core':
            text=(HERE/'control.vive').read_text().splitlines()
            text[0]='import '+os.path.relpath(selected_provider,directory)
            program.write_text('\n'.join(text)+'\n')
        else:
            storage,calls=label.split('-')
            receipt=json.loads(run(directory.name+'-emit',[sys.executable,compiler,HERE/'program.vive',
                '--provider',selected_provider,'--interface',interface,'--entry','header',
                '--storage',storage,'--calls',calls,'--output',program]))
            assert receipt['normal_admission'] is False and receipt['api']['profile']=='scalar-0-internal-byte-views'
        run(directory.name+'-admit',[core/'.lake/build/bin/vive','check',program])
        generated=directory/'generated.c'
        generated.write_text(run(directory.name+'-export',[native,'export',program,'surface_export','vive_source'],emission=True))
        return program,generated
    save()
    try:
        with compiler_snapshot(AV1 / 'emit.py') as compiler:
            data['cc']=run('compiler-version',['clang-18','--version'])
            data['size_tool']=run('size-version',['size','--version'])
            data['strip_tool']=run('strip-version',['strip','--version'])
            interface=out/'interface.json';interface.write_text(run('declarations',[core/'.lake/build/bin/declarations',provider]))
            guard_interface=out/'guard-interface.json'
            guard_interface.write_text(run('guard-declarations',[core/'.lake/build/bin/declarations',HERE/'domain-provider.vive']))
            selected=lambda p:next(q for q in json.loads(p.read_text())['procedures'] if q['name']=='av1_sized_obu_header')
            assert selected(interface)==selected(guard_interface)
            rows=tape.decode((AV1/'headers.bin').read_bytes())
            cases=[dict(bytes=r['bytes'],inputs=[],ok=True,words=[1,*r['words']] if r['ok'] else [0,0,0,0]) for r in rows]
            (out/'cases.json').write_text(json.dumps(cases))
            flags=['clang-18','-std=c11','-I',core/'runtime']
            for subject in SUBJECTS:
                directory=out/subject;directory.mkdir()
                program,generated=emit(subject,directory,provider,interface,compiler)
                observed=json.loads(run(subject+'-reference',[lake,'env','lean','--run',AV1/'Reference.lean',
                    program,'surface_export',out/'cases.json'],cwd=core))
                assert observed==dict(cases=4381,accepted=4381,refused=0,unchanged_memory=4381,allocations=0)
                data['reference_observations']+=4381
                guard=out/('guard-'+subject);guard.mkdir()
                _,guard_c=emit(subject,guard,HERE/'domain-provider.vive',guard_interface,compiler)
                data['subjects'].append(dict(subject=subject,core_bytes=program.stat().st_size,c_bytes=generated.stat().st_size))
                for mode,options in MODES.items():
                    obj=directory/(mode+'.o');run(subject+'-'+mode+'-object',[*flags,*options,'-fPIC','-c',generated,'-o',obj])
                    for name,observer,expected,extra in [('headers',AV1/'source-headers.c','4381 1574 2807\n',['-DOUTPUTS=4']),
                            ('aliases',AV1/'aliases.c','7\n',[])]:
                        binary=directory/(mode+'-'+name)
                        run(subject+'-'+mode+'-'+name+'-link',[*flags,*options,*extra,obj,observer,'-o',binary])
                        stdout=run(subject+'-'+mode+'-'+name,[binary,*([AV1/'headers.bin'] if name=='headers' else [])])
                        assert stdout==expected
                        data['native_observations']+=4381 if name=='headers' else 7
                    guard_binary=guard/mode
                    run(subject+'-'+mode+'-guard-build',[*flags,*options,guard_c,HERE/'domains.c','-o',guard_binary])
                    assert run(subject+'-'+mode+'-guards',[guard_binary])=='6 domain/publication controls\n'
                    data['native_observations']+=6
                    if mode=='sanitized':continue
                    shared=directory/(mode+'.so')
                    run(subject+'-'+mode+'-shared',[*flags,*options,'-shared',obj,'-o',shared])
                    observer=directory/(mode+'-headers')
                    stripped=directory/(mode+'-stripped');stripped.write_bytes(observer.read_bytes());stripped.chmod(0o755)
                    run(subject+'-'+mode+'-strip',['strip','--strip-all',stripped])
                    sizes=run(subject+'-'+mode+'-size',['size','-B',obj,shared,observer,stripped])
                    parsed=[dict(zip(('text','data','bss'),map(int,line.split()[:3]))) for line in sizes.splitlines()[1:]]
                    assert len(parsed)==4
                    data['artifacts'].append(dict(subject=subject,mode=mode,object_bytes=obj.stat().st_size,
                        shared_bytes=shared.stat().st_size,executable_bytes=observer.stat().st_size,
                        stripped_executable_bytes=stripped.stat().st_size,
                        sections=dict(zip(('object','shared','executable','stripped'),parsed))))
                    if mode in ('O2','Oz'):
                        run(subject+'-'+mode+'-bench-link',[*flags,*options,obj,HERE/'bench.c','-o',directory/(mode+'-bench')])
                save()
            data['qualification_complete']=True;save()
            # Warm full pipelines, including query/startup; no controlled cold-cache claim.
            for iteration in range(3):
                order=SUBJECTS if iteration%2==0 else list(reversed(SUBJECTS))
                for subject in order:
                    directory=out/('compile-'+str(iteration)+'-'+subject);directory.mkdir()
                    begin=len(data['commands']);query=directory/'interface.json'
                    if subject!='core':query.write_text(run(directory.name+'-query',[core/'.lake/build/bin/declarations',provider]))
                    _,generated=emit(subject,directory,provider,query,compiler)
                    obj=directory/'result.o';run(directory.name+'-clang',[*flags,'-O2','-fPIC','-c',generated,'-o',obj])
                    run(directory.name+'-link',[*flags,'-O2','-shared',obj,'-o',directory/'result.so'])
                    commands=data['commands'][begin:]
                    data['compiler_runs'].append(dict(subject=subject,iteration=iteration,commands=[r['label'] for r in commands],
                        elapsed_seconds=sum(r['elapsed_seconds'] for r in commands),
                        user_seconds=sum(r['user_seconds'] for r in commands),system_seconds=sum(r['system_seconds'] for r in commands),
                        peak_rss_kib=max(r['max_rss_kib'] for r in commands)))
            for iteration in range(9):
                order=SUBJECTS[iteration%7:]+SUBJECTS[:iteration%7]
                if iteration%2:order=list(reversed(order))
                for mode in ('O2','Oz'):
                    for subject in order:
                        result=json.loads(run('runtime-'+str(iteration)+'-'+mode+'-'+subject,
                            [out/subject/(mode+'-bench'),AV1/'headers.bin','1000']))
                        assert result['cases']==4381 and result['calls']==4381000 and result['nanoseconds']>0
                        data['runtime'].append(dict(subject=subject,mode=mode,iteration=iteration,**result))
            import tiktoken
            data['tokenizer_version']=importlib.metadata.version('tiktoken')
            for name in ('cl100k_base','o200k_base'):
                enc=tiktoken.get_encoding(name);count=lambda s:len(enc.encode(s))
                surface=count((HERE/'program.vive').read_text());control=count((HERE/'control.vive').read_text())
                common=count(provider.read_text())
                data['tokens'][name]=dict(surface=surface,core=control,common_provider=common,
                    client_ratio=surface/control,with_provider_ratio=(surface+common)/(control+common),
                    whole_agent_measured=False)
            data['summary']={s:dict(compiler_median_seconds=statistics.median(r['elapsed_seconds'] for r in data['compiler_runs'] if r['subject']==s),
                runtime_median_ns_per_call={m:statistics.median(r['nanoseconds']/r['calls'] for r in data['runtime'] if r['subject']==s and r['mode']==m) for m in ('O2','Oz')}) for s in SUBJECTS}
            data['status']='passed';save()
            print(json.dumps(dict(status='passed',reference=data['reference_observations'],native=data['native_observations'],
                artifacts=len(data['artifacts']),compiler_runs=len(data['compiler_runs']),runtime_samples=len(data['runtime']),tokens=data['tokens']),indent=2))
    except BaseException:
        data['status']='failed';save();raise


if __name__=='__main__':main()
