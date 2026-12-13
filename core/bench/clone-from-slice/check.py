"""Compare actual Rust clone_from_slice against complete Vive contents and owner lifetimes."""
import argparse
import json
import os
from itertools import product
from pathlib import Path
import subprocess
import sys
from fixture import render

here=Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2]))
from core.bench.host_oracle import check_history, word_view
from core.tests.integration.reference_cases import Call

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('issuer',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('--borrowed',action='store_true')
options=parser.parse_args()
issuer,out=options.issuer,options.out
out.mkdir()
bins=issuer/'.lake/build/bin'
src=here/'owners.vive'
if options.borrowed:
    src=out/'owners-borrowed.vive'
    src.write_text(render(out,borrowed=True))
forever=2**64-1

def run(argv,inp=None):
    p=subprocess.run(argv,input=inp,capture_output=True,text=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stdout[-500:],p.stderr[-1600:]))
    return p.stdout

def replay(name,cases):
    tape=''.join(' '.join(map(str,c))+'\n' for c in cases)
    gold=run([out/'stock'],tape)
    fast=run([out/'release'],tape)
    fatal=run([out/'fatal'],tape)
    (out/(name+'-cases.tsv')).write_text(tape)
    for impl,data in [('stock',gold),('native',fast),('fatal',fatal)]:
        (out/(name+'-'+impl+'.tsv')).write_text(data)
    for c,stock,native,checked in zip(cases,gold.splitlines(),fast.splitlines(),fatal.splitlines(),strict=True):
        assert native==stock==checked,(c,stock,native,checked)
    return fast.splitlines()

checked=run([bins/'vive','check',src]).strip()
rust=run([os.environ['RUSTC'],'--version']).strip()
assert rust.startswith('rustc 1.88.0 ')
run([os.environ['RUSTC'],'--edition=2021','-C','opt-level=3','-C','panic=unwind',here/'stock.rs','-o',out/'stock'])
(out/'unit.c').write_text(run([bins/'nativeC','export',src,'clone_case','vive_clone_case']))
for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
    run([os.environ['CC'],*flags,'-std=c11','-DVIVE_OWNER_TRACE_CAPACITY=128','-I',issuer/'runtime','-I',out,here/'native.c','-o',out/name])
normal=set()
for n in (0,1,2,5,9,17,33):
    ranges={(0,n),(0,0),(n,n),(1,n-1) if n>=2 else (0,n),(0,n+1),(n+1,n),(forever,forever)}
    for lo,hi in ranges:
        length=hi-lo if lo<=hi<=n else n
        for m,halt,mode in product({0,length,min(33,length+1),max(0,length-1)},{0,length//2,forever},(1,2)):
            normal.add((n,m,lo,hi,halt,mode,-1))
normal=sorted(normal)
raw=replay('ordinary',normal)
denied=[]
for case,line in zip(normal,raw,strict=True):
    n,m,lo,hi,halt,mode,_=case
    if n in (0,2,5,9) and hi<=n and hi-lo==m and halt==forever:
        count=int(line.split('|')[0].split()[2])
        denied.extend([(*case[:-1],i) for i in range(count)])
faults=replay('denied',denied)
refs=[]
summary={'complete':0,'mismatched':0,'interrupted':0,'construction_refused':0,'released':0}
for i,(case,line) in enumerate(zip(normal+denied,raw+faults,strict=True)):
    header,image,events=(s.split() for s in line.split('|'))
    ok,edge,attempts=map(int,header)
    summary[{11:'complete',13:'mismatched',17:'interrupted',0:'construction_refused'}[edge]]+=1
    summary['released']+=len(events)
    if i%31==0 or (i>=len(normal) and i%7==0):
        slots = case[0] + case[1] + 2
        words = list(map(int, image)) if ok else []
        if ok:
            assert len(words) == slots
        dst, after = word_view(words, slots)
        call = Call("clone_case", (dst, *case[:-1]), edge if ok else None,
                    after=after, fuel=2_000_000, deny=case[-1])
        row = (*case[:-1], 99999 if case[-1] < 0 else case[-1], ok, edge, *image)
        refs.append((row, call))
count = check_history(issuer, src, out, refs)
reference = f"{count} complete clone-from histories"
lib="std.slice_clone (CloneFrom, CloneFromVisit, slice_clone_from, slice_clone_from_next)\nimport std.owned_vector (Vector)"
itemlib=os.path.relpath(here.parent/'slice-fill/item.vive',out)
negatives={
'crossed':('scoped record belongs to a different view','''pub proc bad(a:slice<word>, b:slice<word>, scan:CloneFrom<word>@a) ok a b err a b
  locals visit:CloneFromVisit<word>@b old:word item:ref<word>
  call slice_clone_from_next<word> b scan visit old item else failed
  fault
failed:
  fault
end'''),
'abandoned':('disposer','''pub proc bad(a:slice<FillItem>, visit:CloneFromVisit<FillItem>@a) ok a err a
  drop visit
  return ok
end'''),
'aliased':('has a live read span or reference','''pub proc bad(vec:Vector<word>) ok vec err vec
  locals src:slice<word> scan:CloneFrom<word>@src
  slice.open src vec 0 1 else failed
  call slice_clone_from<word> src vec 0 1 scan else failed
  fault
failed:
  fault
end''')}
errors={}
for name,(reason,body) in negatives.items():
    file=out/(name+'.vive')
    file.write_text(f'import {lib}\nimport "{itemlib}" (FillItem)\n{body}\n')
    for check,argv in [('check',[bins/'vive','check',file]),('export',[bins/'nativeC','export',file,'bad','abi_bad'])]:
        p=subprocess.run(argv,capture_output=True,text=True)
        assert p.returncode==1 and reason in p.stderr,(name,check,p.stderr)
        errors[name+'/'+check]=p.stderr.strip()
if options.borrowed:
    overlap = here / 'borrowed-overlap.vive'
    for name, argv in [('check', [bins/'vive', 'check', overlap]),
                       ('export', [bins/'nativeC', 'export', overlap, 'run', 'abi_overlap'])]:
        result = subprocess.run(argv,capture_output=True,text=True)
        assert result.returncode == 1 and 'has a live read span or reference' in result.stderr, result.stderr
        errors['borrowed-overlap/'+name] = result.stderr.strip()
report=dict(borrowed=options.borrowed,source=run(['git','-C',here,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
            checked=checked,rust=rust,normal=len(normal),physical_denials=len(denied),totals=summary,reference=reference,refusals=errors)
(out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
print(len(normal),len(denied),summary,reference)
