#!/usr/bin/env python3
"""Warm alternating process trials on already-qualified, retained fixture artifacts."""
import argparse
import json
import os
from pathlib import Path
import random
import resource
import statistics
import subprocess
import time

ROOT=Path(__file__).resolve().parents[4]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--before',required=True,type=Path)
    p.add_argument('--after',required=True,type=Path)
    p.add_argument('--artifacts',required=True,type=Path)
    p.add_argument('--core-tools-built-from',required=True)
    p.add_argument('--rounds',type=int,default=21)
    args=p.parse_args();assert args.rounds>=7
    out=args.artifacts.resolve();out.mkdir(parents=True,exist_ok=False)
    built=subprocess.check_output(['git','rev-parse',args.core_tools_built_from],cwd=ROOT,text=True).strip()
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    assert not subprocess.check_output(['git','diff',built,'HEAD','--','core'],cwd=ROOT,text=True)
    available=sorted(os.sched_getaffinity(0));cpu=available[0];os.sched_setaffinity(0,{cpu})
    report=dict(status='running',source_revision=pin,core_tools_built_from=built,rounds=args.rounds,cpu=cpu,
                ordering_seed=2301,scope='Warm process-inclusive wall/child-CPU timings of two retained fixtures. One pinned CPU; no frequency control, cold-build, whole-project or throughput claim.',arms={},commands=[],runs=[])
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    jobs=[]
    for arm,base in [('before',args.before.resolve()),('after',args.after.resolve())]:
        original=json.loads((base/'report.json').read_text());assert original['status']=='passed'
        report['arms'][arm]=dict(source_revision=original['source_revision'],qualification_route=original['qualification_route'])
        for policy in ('replacement','preservation'):
            label='explicit-'+policy+'-inline-original'
            exported=next(c for c in original['commands'] if c['label']==label+'-export')
            argv=[s.replace('$VIVE_ROOT',str(ROOT)).replace('$RUNS',str(base)) for s in exported['argv']]
            source=Path(argv[2]);c=source.parent/'generated.c';binary=source.parent/'O2'
            actual=subprocess.run(argv,cwd=ROOT/'core',text=True,capture_output=True,timeout=180)
            assert actual.returncode==0 and not actual.stderr and actual.stdout==c.read_text()
            stages={'core-check':[ROOT/'core/.lake/build/bin/vive','check',source],
                    'core-to-c':argv,'clang-O2':['clang-18','-std=c11','-O2','-I',ROOT/'core/runtime','-c',c,'-o',out/(arm+'-'+policy+'.o')]}
            for stage,command in stages.items():
                key=arm+'-'+policy+'-'+stage;command=list(map(str,command))
                jobs.append((key,command))
                normalized=[s.replace(str(base),'$'+arm.upper()).replace(str(out),'$RUNS').replace(str(ROOT),'$VIVE_ROOT') for s in command]
                report['commands'].append(dict(id=key,argv=normalized,core_bytes=source.stat().st_size,c_bytes=c.stat().st_size,fixture_elf_bytes=binary.stat().st_size))
    report['clang']=subprocess.check_output(['clang-18','--version'],text=True).splitlines()[0]
    def execute(key,command,round_index):
        child=resource.getrusage(resource.RUSAGE_CHILDREN);cpu_start=child.ru_utime+child.ru_stime;start=time.perf_counter_ns()
        result=subprocess.run(command,cwd=ROOT/'core',text=True,capture_output=True,timeout=180)
        elapsed=time.perf_counter_ns()-start;child=resource.getrusage(resource.RUSAGE_CHILDREN)
        assert result.returncode==0 and not result.stderr,(key,result.returncode,result.stderr)
        if round_index>=0:
            report['runs'].append(dict(id=key,round=round_index,elapsed_ns=elapsed,child_cpu_seconds=child.ru_utime+child.ru_stime-cpu_start,exit_code=result.returncode,stdout_bytes=len(result.stdout.encode())))
    for key,command in jobs:execute(key,command,-1)
    rng=random.Random(2301)
    for i in range(args.rounds):
        order=list(jobs);rng.shuffle(order)
        for key,command in order:execute(key,command,i)
        save()
    report['summary']={key:dict(median_ns=statistics.median(r['elapsed_ns'] for r in report['runs'] if r['id']==key),
        min_ns=min(r['elapsed_ns'] for r in report['runs'] if r['id']==key),max_ns=max(r['elapsed_ns'] for r in report['runs'] if r['id']==key)) for key,_ in jobs}
    report['status']='passed';save()
    for policy in ('replacement','preservation'):
        for stage in ('core-check','core-to-c','clang-O2'):
            before=report['summary']['before-'+policy+'-'+stage]['median_ns'];after=report['summary']['after-'+policy+'-'+stage]['median_ns']
            print(policy,stage,round(before/1e6,3),round(after/1e6,3),'ms',round(after/before,3),'ratio')


if __name__=='__main__':main()
