"""Compare double-ended drain with Rust and check minimum physical movement on actual rings."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys
from client import HERE,CORE,make

issuer,out=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/'.lake/build/bin'
maximum=2**64-1
def run(argv,data=None):
    p=sp.run(argv,text=True,capture_output=True,input=data)
    if p.returncode:raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1600:]))
    return p.stdout
def tape(rows):return ''.join(' '.join(map(str,r))+'\n' for r in rows)
def cases():
    result=set()
    for n in (0,1,3,5,8,11):
        pos=sorted({0,1,min(n,2),n//2,max(0,n-1),n,n+1,maximum})
        ranges={(i,j) for i,j in product(pos,repeat=2) if i<=j<=n}
        ranges.update([(0,n+1),(1,0),(maximum,maximum)])
        for lo,hi in ranges:
            length=max(0,min(n,hi)-min(n,lo))
            for cap,front,style,limit in product({0,n,n+2},{0,n//2,n},range(3),{0,1,length//2,length,length+2}):
                result.add((cap,n,front,lo,hi,style,limit))
    return sorted(result)

@cache
def setup(cap,n,front,owned,denied):
    order=[];where={};attempt=0
    size=1<<(cap-1).bit_length() if cap else 0
    def alloc():
        nonlocal attempt
        v=attempt;attempt+=1
        return v if v!=denied else None
    if cap and alloc() is None:return False,attempt,[],where
    for id in range(n):
        if owned:
            ordinal=alloc()
            if ordinal is None:return False,attempt,order,where
            where[id]=ordinal
        if len(order)==size:
            if alloc() is None:return False,attempt,[id,*order],where
            size=2*size if size else 4
        if id<front:order.insert(0,id)
        else:order.append(id)
    return True,attempt,order,where

def observe(unit,source,kind):
    for name in ('drain_range','fold_item','deque_drain_finish_empty'):
        symbol=run(['lean','--run',CORE/'bench/slice-match/query-only/Worker.lean',source,'drained',name]).strip()
        body,=re.findall(r'^static inline (?:bool|int) '+symbol+r'\([^\n]+\) \{\n.*?^\}',unit,re.M|re.S)
        args=body.splitlines()[0].split('(',1)[1].split(')',1)[0].split(',')
        val=lambda i:('*' if '*' in args[i] else '')+f'a{i}'
        if name=='drain_range':
            marked=body.replace(') {\n',f') {{\n  begin(&a0->f0,a0->f1,{val(1)},{val(2)});\n',1)
            for edge in ('true','false'):
                marked=marked.replace('return '+edge+';',f'finish(&a0->f0,a0->f1); return {edge};')
        elif name=='fold_item':
            id=f'({val(0)})>>3' if kind=='word' else 'a0->f0'
            marked=body.replace(') {\n',f') {{\n  record_yield({id});\n',1)
        else:
            assert body.count('vv_slots_vacate(')==1
            marked=body.replace('vv_slots_vacate(','++moved; vv_slots_vacate(')
        unit=unit.replace(body,marked)
    return unit

rows=cases()
rustc=os.environ.get('RUSTC','rustc');version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
gold={}
with (out/'rust.tsv').open('w') as f:
    for case,line in zip(rows,run([out/'stock'],tape(rows)).splitlines(),strict=True):
        h,yielded,remain,drops=line.split('|')
        gold[case]=(int(h),list(map(int,yielded.split())),list(map(int,remain.split())),list(map(int,drops.split())))
        print(*case,line,sep='\t',file=f)
summary=dict(rust=version,rust_cases=len(rows),roots={})
for kind in ('word','owner'):
    owned=kind=='owner';d=out/kind;d.mkdir();src=make(d,kind)
    (d/'checked.stdout').write_text(run([bins/'vive','check',src]))
    unit=run([bins/'nativeC','export',src,'drained','vive_drain'])
    trials=[(*c,-1) for c in rows]
    for c in rows:
        cap,n,front,lo,hi,style,limit=c
        if lo==0 and hi==n and front in {n//2,n} and limit==1 and style==2:
            trials.extend((*c,denied) for denied in range(setup(cap,n,front,owned,-1)[1]))
    outputs={}
    for label,body in [('pristine',unit),('observed',observe(unit,src,kind))]:
        sub=d/label;sub.mkdir();(sub/'unit.c').write_text(body)
        flags=(['-DPRISTINE'] if label=='pristine' else [])+(['-DWORD'] if not owned else [])
        run([os.environ.get('CC','clang-18'),'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all',
             *flags,'-I',issuer/'runtime','-I',sub,HERE/'host.c','-o',sub/'native'])
        raw=run([sub/'native'],tape(trials));(sub/'observed.tsv').write_text(raw);outputs[label]=raw.splitlines()
    assert outputs['pristine']==outputs['observed'][::2]
    releases=moves=wrapped=pending=denials=different_order=0;refs=[]
    for i,(trial,raw,detail) in enumerate(zip(trials,outputs['pristine'],outputs['observed'][1::2],strict=True)):
        c,denied=trial[:-1],trial[-1];cap,n,front,lo,hi,style,limit=c
        ok,attempts,created,where=setup(cap,n,front,owned,denied)
        line=raw.split(maxsplit=3)
        if ok:
            h,visited,remain,stock_drops=gold[c]
            valid=lo<=hi<=n
            close_order=created[lo:hi] if valid else []
            unvisited=[x for x in close_order if x not in visited]
            release_ids=visited+unvisited+remain
            assert sorted(stock_drops)==sorted(release_ids)
            different_order+=stock_drops!=release_ids
            pending+=bool(unvisited)
        else:
            h=0;visited=[];remain=[];release_ids=created;denials+=1
        assert tuple(map(int,line[:3]))==(ok,h,attempts),(kind,trial,raw,h,attempts)
        actual=[tuple(map(int,v.split(','))) for v in line[3].split()] if len(line)>3 else []
        assert actual==([(where[x],16,x&3) for x in release_ids] if owned else []),(kind,trial,actual,release_ids)
        releases+=len(actual)
        before,yields,after=detail.split('|')
        opened,head,count,size,moved=map(int,before.split())
        assert opened==ok and list(map(int,yields.split()))==visited and list(map(int,after.split()))==remain,(kind,trial,detail)
        if ok:
            assert count==n
            wrapped+=head+n>size;moves+=moved
        if i%227==0:
            args=[bins/'nativeC','reference',src,'drained',*map(str,c),'--fuel','300000']
            if denied>=0:args+=['--deny-allocation',str(denied)]
            ref=json.loads(run(args))
            assert ref==dict(status='ok' if ok else 'err',result=h if ok else None),(trial,ref)
            refs.append([trial,ref])
    (d/'reference.json').write_text(json.dumps(refs)+'\n')
    summary['roots'][kind]=dict(histories=len(trials),setup_refusals=denials,wrapped=wrapped,partial_close=pending,
                      exact_original_moves=moves,releases=releases,reference=len(refs),different_rust_release_order=different_order)
summary.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip())
(out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary)
