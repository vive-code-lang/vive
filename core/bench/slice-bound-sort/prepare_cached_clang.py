"""Qualify and time Clang++ cached keys against the original checked Vive provider."""
import argparse
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile

from check_words import CORE, HERE, run
from prepare_cached_clock import CASES


def command(args,env=None):
    job=subprocess.run(args,env=env,text=True,capture_output=True)
    if job.returncode:
        raise RuntimeError((list(map(str,args)),job.returncode,job.stderr[-2500:]))
    return job.stdout


def check_outputs(out, refs, cases, symbol):
    observations=[]
    for label,*fields in cases:
        expected_calls=fields[0]-fields[1]
        if expected_calls<2:expected_calls=0
        results={}
        literal=[]
        for arm,exe in refs.items():
            stem=out/'full'/(arm+'-'+label)
            out_file=stem.with_suffix('.u64le')
            count_file=stem.with_suffix('.count')
            env=dict(os.environ,VIVE_CACHED_OUTPUT=str(out_file),VIVE_CACHED_COUNT=str(count_file))
            if arm=='vive':
                raw=stem.with_suffix('.profraw')
                env['LLVM_PROFILE_FILE']=str(raw)
            answer=list(map(int,command([exe,*map(str,fields),'1'],env).split()))
            if arm=='vive':
                profile=stem.with_suffix('.profdata')
                command(['llvm-profdata-18','merge','-sparse',raw,'-o',profile])
                counts=command(['llvm-profdata-18','show','--all-functions','--counts',profile])
                stem.with_suffix('.functions').write_text(counts)
                match=re.search(r'(?:\A|\n)  [^\n]*:'+re.escape(symbol)+r':\n(?:(?!\n  \S)[\s\S])*?Function count: (\d+)',counts)
                calls=int(match[1]) if match else 0
                count_file.write_text(str(calls)+'\n')
            else:
                calls=int(count_file.read_text())
            assert calls==expected_calls,(arm,label,calls,expected_calls)
            words=out_file.read_bytes()
            assert len(words)==fields[0]*8
            literal.append(words)
            results[arm]=dict(calls=calls,output=out_file.name,digest=answer[0])
        assert literal[0]==literal[1]==literal[2]
        assert len({v['digest'] for v in results.values()})==1
        observations.append(dict(label=label,n=fields[0],cut=fields[1],direction=fields[2],shape=fields[3],arms=results))
    return observations


def prepare(issued,original,out):
    out.mkdir();(out/'full').mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC'];cxx=os.environ.get('CXX','clang++-18')
    provider=json.loads((issued/'qualification.json').read_text())
    native=issued/'native'
    flags=['-O3','-march=x86-64-v3']
    driver=out/'driver.o';pad=out/'pad.o'
    command([cc,*flags,'-std=c11','-c',HERE/'clock_host.c','-o',driver])
    command([cc,'-c',original/'pad.S','-o',pad])
    cpp=out/'clang.o';cpp_trace=out/'clang-trace.o'
    for obj,extra in [(cpp,[]),(cpp_trace,['-DCACHED_TRACE'])]:
        command([cxx,'-std=c++20',*flags,*extra,'-c',HERE/'cached_clock.cpp','-o',obj])
    # Coverage instruments the already-issued C so the original timed ELF remains exact.
    checkout=out/'profile-source';checkout.mkdir()
    archive=subprocess.check_output(['git','-C',CORE.parent,'archive',provider['source'],'core/std','core/bench/slice-bound-sort/host.vive'])
    with tarfile.open(fileobj=io.BytesIO(archive)) as source:source.extractall(checkout,filter='data')
    symbol=command(['lean','--run',HERE/'CachedProjection.lean',checkout/'core/bench/slice-bound-sort/host.vive']).strip()
    (out/'projection-symbol.txt').write_text(symbol+'\n')
    counted=out/'Words_cached_child.o'
    command([cc,'-O1','-g','-fprofile-instr-generate','-fcoverage-mapping','-I',CORE/'runtime','-c',
             native/'Words_cached_child.c','-o',counted])
    members=[p for p in sorted((issued/'release').glob('*.o')) if p.name!=counted.name]
    counted_lib=out/'libcounted.a'
    command(['ar','rcs',counted_lib,counted,*members])
    runtime=Path(command([cc,'-print-resource-dir']).strip())/'lib/linux/libclang_rt.profile-x86_64.a'
    if not runtime.is_file():
        runtime=Path('/tmp/xatu-runtime18/resource/lib/linux/libclang_rt.profile-x86_64.a')
    assert runtime.is_file()
    traces={'clang':out/'clang-trace','rust':out/'rust-trace','vive':out/'vive-trace'}
    command([cxx,*flags,driver,cpp_trace,'-o',traces['clang']])
    for arm in ('rust','vive'):
        body=out/(arm+'-trace.a')
        cfg=['--cfg','vive_clock'] if arm=='vive' else []
        command([rust,'--edition=2024','-O','-Ctarget-cpu=x86-64-v3','--crate-type=staticlib','--cfg','cached_trace',
                 *cfg,HERE/'cached_clock.rs','-o',body],dict(os.environ,VIVE_HOST_OWNED_API=str(issued/'api.rs')))
        extra=[counted_lib,'-Wl,-u,__llvm_profile_runtime',runtime] if arm=='vive' else []
        command([cc,*flags,driver,body,*extra,'-lm','-ldl','-pthread','-lc','-o',traces[arm]])
    full=check_outputs(out,traces,[*CASES,('empty',0,0,0,0),('singleton',1,0,0,3),('suffix-one',7,6,1,3),('suffix-none',7,7,0,3)],symbol)
    cfg=json.loads((original/'clock-config.json').read_text())
    cfg.update(baselines=['clang'],stage='cached-clang-clock',samples='cached-clang-samples',seed=752411)
    original_exes=json.loads((original/'subjects.json').read_text())
    subjects={k:path for k,path in original_exes.items() if k.startswith('vive/')}
    links={}
    for layout in cfg['layouts']:
        key='clang/'+layout;exe=out/key;exe.parent.mkdir(exist_ok=True)
        link=[cxx,*flags,*([pad] if layout=='clock-padded' else []),driver,cpp,'-o',exe]
        command(link)
        entry=next(l for l in command(['nm','-n',exe]).splitlines() if l.endswith(' T vive_sort_case'))
        subjects[key]=str(exe);links[key]=dict(link=list(map(str,link)),entry=entry)
    assert len({b['entry'].split()[0] for b in links.values()})==2
    controls={};golds={}
    for i,(label,*fields) in enumerate(CASES):
        gold=full[i]['arms']['clang']['digest']
        golds[str(i)]=gold
        for key,exe in subjects.items():
            outcome=list(map(int,command([exe,*map(str,fields),'1']).split()))
            assert outcome[0]==gold and outcome[1]>0
            controls[key+'/'+label]=outcome
    info=dict(subject_source=provider['source'],preparation_source=command(['git','-C',CORE,'rev-parse','HEAD']).strip(),
              checked_provider=str(issued/'release/libvive_host_owned.a'),original_timing=str(original),
              clang=command([cxx,'--version']).splitlines()[0],rust=command([rust,'--version']).strip(),
              counts='Clang and Rust source counts, Clang instrumentation of exact original emitted Vive projection',
              cpp_source=str(HERE/'cached_clock.cpp'),full_cases=full,preflights=len(controls))
    for name,data in [('profile',info),('controls',controls),('bindings',links),('digests',golds),('subjects',subjects),('clock-config',cfg)]:
        (out/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(preflights=len(controls),full_cases=len(full),projection=symbol)),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--issued',type=Path,required=True);p.add_argument('--original',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();prepare(args.issued,args.original,args.out)
