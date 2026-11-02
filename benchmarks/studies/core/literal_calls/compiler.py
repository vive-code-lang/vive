#!/usr/bin/env python3
"""Measure actual nativeC instruction counts and Clang/GCC objects for literal loop-call selection."""
import argparse
import csv
import filecmp
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.core.literal_calls import http_control, output_copy, sources
from benchmarks.studies.core.resources.issuer import elf

MODES = {'clang-O2':('cc','-O2'), 'clang-Os':('cc','-Os'), 'gcc-O2':('gcc','-O2')}
CLOCKS = ('unrolled','factored','http','cbor','resource')


def emit(command, env, dest, profile=None):
    if profile:
        command=['valgrind','--tool=callgrind','--log-file='+str(profile.with_suffix('.log')),
                 '--callgrind-out-file='+str(profile),*command]
    with dest.open('wb') as f:
        subprocess.run(command,env=env,stdout=f,check=True)
    if profile:
        return int(re.search(r'(?m)^totals: (\d+)$',profile.read_text())[1])


def object_file(unit,issuer,args,mode):
    tool,opt=MODES[mode];obj=unit.with_suffix('.'+mode+'.o')
    subprocess.run([getattr(args,tool),'-std=c11',opt,'-fPIC','-I',issuer['core']/'runtime','-c',unit,'-o',obj],check=True)
    return obj


def registry(issuers,args,out):
    if args.registry=='changed':
        with (sources.HERE/'changed-exports.tsv').open() as f:
            requests=[(r['source'],r['procedure']) for r in csv.DictReader(f,delimiter='\t')]
    else:
        tree=issuers['parent']['inputs']/'public'
        requests=[(str(p.relative_to(tree)),name) for p in sorted((tree/'ports').rglob('*.vive'))
                  for name in re.findall(r'(?m)^proc\s+([^\s<>]+)\s',p.read_text())]
    result=[];out.mkdir(exist_ok=True)
    for index,(path,name) in enumerate(requests):
        calls={}
        for role in ('parent','candidate'):
            issuer=issuers[role]; src=issuer['inputs']/'public'/path
            calls[role]=subprocess.run([issuer['binary'],'export',src,name,'vive_registry_probe'],capture_output=True,
                                       env={**os.environ,'VIVE_STDLIB':str(issuer['std'])})
        left,right=calls.values()
        if left.returncode!=right.returncode or left.stderr!=right.stderr:
            raise ValueError(f'original compiler pair changed admission or diagnostics for {path} {name}')
        row={'source':path,'procedure':name,'exit':left.returncode,'changed_C':left.stdout!=right.stdout}
        if row['changed_C']:
            folder=out/str(index);folder.mkdir(exist_ok=True);row['objects']={}
            for mode in MODES:
                objects={}
                for role,call in calls.items():
                    arm=folder/role;arm.mkdir(exist_ok=True);unit=arm/'root.c';unit.write_bytes(call.stdout)
                    objects[role]=object_file(unit,issuers[role],args,mode)
                row['objects'][mode]={'identical':filecmp.cmp(*objects.values(),shallow=False),
                                      'text_bytes':{k:elf(p)['text_bytes'] for k,p in objects.items()}}
        result.append(row)
    return result


def measure(args,out):
    issuers=sources.selections(args)
    cases = ([args.case] if args.case else list(sources.CASES) if args.full
             else ['cbor', 'http-response'] if args.copy_controls else ['unrolled'])
    env={r:{**os.environ,'VIVE_STDLIB':str(v['std'])} for r,v in issuers.items()}
    records=[]
    for case in cases:
        folder=out/case;folder.mkdir(exist_ok=True);observations={};objects={}
        for role,issuer in issuers.items():
            arm=folder/role;arm.mkdir(exist_ok=True);unit=arm/'unit.c';emit(sources.invocation(issuer,case),env[role],unit)
            objects[role]={m:object_file(unit,issuer,args,m) for m in (MODES if args.full else ('clang-O2',))}
            text=unit.read_text();observations[role]={'emitted_C_bytes':unit.stat().st_size,'selected_sites':text.count('[[clang::always_inline]]'),
                                                     'objects':{m:elf(p) for m,p in objects[role].items()},'compiler_Ir':[]}
        equal={}
        for a,b in [('parent','candidate'),('before','after')]:
            if a not in issuers or b not in issuers:continue
            equal[a+'/'+b]={m:filecmp.cmp(objects[a][m],objects[b][m],shallow=False) for m in objects[a]}
            if not args.check_only and case in CLOCKS:
                for i,r in enumerate((a,b,b,a) if args.full else (a,b)):
                    arm=folder/r;profile=arm/f'compiler-{i}.callgrind';unit=arm/f'compiler-{i}.c'
                    ir=emit(sources.invocation(issuers[r],case),env[r],unit,profile)
                    if not filecmp.cmp(unit,arm/'unit.c',shallow=False):raise ValueError(f'{r} compiler measurement changed the emitted unit')
                    observations[r]['compiler_Ir'].append(ir)
        record = dict(case=case, arms=observations, identical_objects=equal)
        if args.copy_controls and case in ('cbor', 'http-response'):
            record['copy_control'] = output_copy.measure(case, folder, issuers, objects, args, object_file)
        records.append(record)
    return dict(study='core-literal-loop-call-exports',scope='whole nativeC export Callgrind Ir and separately compiled native objects',
                issuers={k:v['revision'] for k,v in issuers.items()},cases=records,
                registry=registry(issuers,args,out/'registry') if args.registry else [],
                broad_http=http_control.measure(issuers,out/'broad-http',args) if args.broad_http else {})


def main():
    ap=argparse.ArgumentParser(description=__doc__);sources.arguments(ap)
    ap.add_argument('--case',choices=sources.CASES);ap.add_argument('--gcc',default='gcc')
    ap.add_argument('--broad-http',action='store_true',help='replay the original wider call-site control on the checked HTTP header')
    ap.add_argument('--registry',choices=('changed','all'),help='also compare the 25 originally affected exports or the complete 1,281-request public registry')
    ap.add_argument('--copy-controls', action='store_true',
                    help='restore the pre-unification copy guard in CBOR and HTTP response exports and check the complete output')
    args=ap.parse_args()
    if args.copy_controls:
        args.unification = True
    with tempfile.TemporaryDirectory(prefix='vive-literal-call-compiler-') as temp:
        out=(args.artifacts or Path(temp)).resolve();out.mkdir(parents=True,exist_ok=True)
        report=json.dumps(measure(args,out),indent=2)+'\n'
        if args.report:args.report.write_text(report)
        else:print(report,end='')

if __name__=='__main__':main()
