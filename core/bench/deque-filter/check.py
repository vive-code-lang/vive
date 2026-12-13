"""Compare real Rust retention with checked native visits, survivors and allocation failures."""
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys
from client import CORE, HERE, make
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import worker_symbol

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
bins=issuer/'.lake/build/bin'
def run(argv,data=None):
    p=sp.run(argv,input=data,text=True,capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str,argv)),p.returncode,p.stderr[-1800:]))
    return p.stdout
def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)
def fold(h,x):
    return (33*h+x)%(2**64)
def parse_triplets(s):
    return [tuple(map(int,x.split(','))) for x in s.split()]

def model(case,owned,denied):
    requested,n,front,limit,predicate,mode=case
    ring=[];attempts=0;events=[];visits=[];removed=[]
    cap=requested
    def alloc():
        nonlocal attempts
        number=attempts
        attempts+=1
        return number if number!=denied else None
    def release(x):
        identity,generation,tag,number=x
        if owned:
            events.append((number,16,tag))
            removed.append((identity,generation,tag))
    def fail():
        for x in ring:release(x)
        return False,0,attempts,events,[],[],removed
    if requested and alloc() is None:return fail()
    for identity in range(n):
        number=alloc() if owned else -1
        if number is None:return fail()
        item=(identity,0,identity&3,number)
        if len(ring)==cap:
            if alloc() is None:
                release(item);return fail()
            cap=cap*2 if cap else 4
        if identity<front:ring.insert(0,item)
        else:ring.append(item)
    survivors=[];h=11;seen=0
    for index,x in enumerate(ring):
        if seen==limit:
            survivors.extend(ring[index:]);break
        identity,generation,tag,number=x
        visits.append(identity);h=fold(h,tag)
        if mode==2 and owned:
            new=alloc()
            if new is None:
                survivors.extend(ring[index:]);break
            release(x)
            number=new;generation=1
        if mode:tag^=1
        x=(identity,generation,tag,number)
        keep=(True,False,tag%2==0,tag!=1)[predicate]
        if keep:survivors.append(x)
        else:release(x)
        seen+=1
    h=fold(fold(h,seen),len(survivors))
    for x in survivors:
        h=fold(fold(h,x[0]),x[2]);release(x)
    return True,h,attempts,events,visits,[x[:3] for x in survivors],removed

def observe(unit,source):
    for callee in ('filter_trace','read_tag'):
        symbol = worker_symbol(issuer, source, 'retained', callee)
        pattern=rf'\b{symbol}\([^()\n]+\) \{{\n.*?^\}}'
        body,=re.findall(pattern,unit,re.M|re.S)
        if callee=='read_tag':
            altered=body.replace(') {\n',') {\n  probe(a0);\n',1)
        else:
            altered=body.replace(') {\n',') {\n  start_filter(&a0->f0,a0->f1);\n',1)
            for answer in ('true','false'):
                altered=altered.replace('return '+answer+';', 'finish_filter(&a0->f0,a0->f1); return '+answer+';')
        unit=unit.replace(body,altered)
    return unit

cases=set()
for n in (0,1,3,5,8,11):
    for cap,front,limit,pred,mode in product({0,2,n,n+2},{0,1,n//2,n},{0,1,n//2,n,n+1},range(4),range(3)):
        cases.add((cap,n,front,limit,pred,mode))
cases=sorted(cases)
rustc=os.environ.get('RUSTC','rustc')
version=run([rustc,'--version']).strip()
assert version.startswith('rustc 1.88.0 ')
run([rustc,'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'])
rust=run([out/'stock'],tape(cases)).splitlines()
(out/'stock.tsv').write_text('\n'.join(rust)+'\n')
different_destruction=0
for case,line in zip(cases,rust,strict=True):
    ok,h,_,_,visits,survivors,drops=model(case,True,-1)
    result,originals,seen,release=line.split('|')
    assert ok and int(result)==h and parse_triplets(originals)==survivors and list(map(int,seen.split()))==visits,(case,line)
    actual=parse_triplets(release)
    assert sorted(actual)==sorted(drops),(case,actual,drops)
    different_destruction += actual!=drops

qual=dict(rust=version,rust_cases=len(cases),different_rust_destruction_order=different_destruction,roots={})
for kind in ('word','owner'):
    owned=kind=='owner';d=out/kind;d.mkdir();source=make(d,kind)
    (d/'checked.stdout').write_text(run([bins/'vive','check',source]))
    unit=run([bins/'nativeC','export',source,'retained','vive_retained'])
    trials=[(*c,-1) for c in cases]
    for c in cases:
        cap,n,front,limit,predicate,mode=c
        if front in (n//2,n) and limit in (n//2,n) and predicate==2 and cap in (0,n):
            trials.extend((*c,denied) for denied in range(model(c,owned,-1)[2]))
    output={}
    for role,body in [('pristine',unit),('observed',observe(unit,source))]:
        sub=d/role;sub.mkdir();(sub/'unit.c').write_text(body)
        flags=(['-DPRISTINE'] if role=='pristine' else [])+(['-DWORD'] if not owned else [])
        run([os.environ.get('CC','clang-18'),'-std=c11','-O2','-fsanitize=address,undefined',
             '-fno-sanitize-recover=all',*flags,'-I',issuer/'runtime','-I',sub,HERE/'host.c','-o',sub/'native'])
        raw=run([sub/'native'],tape(trials))
        (sub/'traces.tsv').write_text(raw)
        output[role]=raw.splitlines()
    normal=output['pristine'];observed=output['observed']
    assert observed[::2]==normal
    denied_setup=interrupted=wrapped=wrapped_odd=releases=visits_total=kept=copied=0;refs=[]
    for j,(trial,frame,detail) in enumerate(zip(trials,normal,observed[1::2],strict=True)):
        c,denied=trial[:-1],trial[-1]
        ok,h,attempts,events,visits,survivors,_=model(c,owned,denied)
        fields=frame.split(maxsplit=3)
        assert tuple(map(int,fields[:3]))==(ok,h,attempts),(kind,trial,frame,ok,h,attempts)
        assert parse_triplets(fields[3] if len(fields)>3 else '')==events,(kind,trial,events,frame)
        ring,seq,live=detail.split('|');opened,head,cap,n=map(int,ring.split())
        assert opened==ok and list(map(int,seq.split()))==visits and parse_triplets(live)==survivors,(kind,trial,detail)
        if ok: assert n==c[1]
        if ok and n<=c[0]: assert cap==c[0]
        wrapped+=ok and head+n>cap
        wrapped_odd+=ok and head+n>cap and cap%2==1
        denied_setup+=not ok
        interrupted+=denied>=0 and ok
        releases+=len(events);visits_total+=len(visits);kept+=len(survivors)
        copied+=sum(g for _,g,_ in survivors)
        if j%101==0:
            args=[bins/'nativeC','reference',source,'retained',*map(str,c),'--fuel','300000']
            if denied>=0:args+=['--deny-allocation',str(denied)]
            ref=json.loads(run(args))
            assert ref==dict(status='ok' if ok else 'err',result=h if ok else None),(trial,ref)
            refs.append([trial,ref])
    (d/'reference.json').write_text(json.dumps(refs)+'\n')
    qual['roots'][kind]=dict(normal_histories=len(cases),histories=len(trials),setup_refusals=denied_setup,
                             replacement_refusals=interrupted,wrapped=wrapped,wrapped_odd=wrapped_odd,visits=visits_total,
                             survivors=kept,replacement_survivors=copied,releases=releases,reference=len(refs))
# Malformed clients are rejected before either interpretation or export.
failures={
    'abandon-scan':('disposer',"""proc bad in scan:DequeFilter<word> ok - err -
  drop scan
  return ok
end"""),
    'abandon-visit':('disposer',"""proc bad in visit:DequeFilterVisit<word> ok - err -
  drop visit
  return ok
end"""),
    'private-position':('private',"""proc bad in scan:ref<DequeFilter<word>> pos?:ref<word>@scan ok = pos err =
  ref.field pos scan read
  return ok
end"""),
    'live-probe':('live read span or reference',"""proc bad in scan:DequeFilter<word> ok = err =
  locals anchor:ref<DequeFilter<word>> value:ref<word>
  ref.local anchor scan
  call deque_filter_probe<word> anchor value else no_value
  drop anchor
  call deque_filter_keep_current<word> scan else held
  drop value
  return ok
held:
  drop value
  return err
no_value:
  drop anchor
  return err
end"""),
}
diagnostics={}
for label,(reason,body) in failures.items():
    src=out/(label+'.vive')
    src.write_text('import std.owned_deque (DequeFilter, DequeFilterVisit, deque_filter_keep_current, deque_filter_probe)\n'
                   + body + '\n')
    for name,argv in [('check',[bins/'vive','check',src]),('export',[bins/'nativeC','export',src,'bad','bad'])]:
        result=sp.run(argv,text=True,capture_output=True)
        assert result.returncode==1 and reason in result.stderr.lower(),(label,name,result.stderr)
        diagnostics[label+'-'+name]=result.stderr
(out/'refusals.json').write_text(json.dumps(diagnostics,indent=2)+'\n')
qual['rejected_clients']=list(failures)
qual.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip())
(out/'qualification.json').write_text(json.dumps(qual,indent=2)+'\n')
print(qual)
