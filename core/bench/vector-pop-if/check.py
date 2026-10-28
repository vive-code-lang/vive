"""Observe the original tail, retained mutations, deferred ownership and exact allocation refusals."""
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = 2**64-1


def fold(h, v):
    return (33*h+v)&MASK


def model(case, deny):
    n, mode, steps, shape = case
    original = [(i+1, i if shape==0 else i&3) for i in range(n)]
    if 0 <= deny <= n:
        return 0, 0, deny+1, [], [], original[:max(0,deny-1)][::-1]
    items = original.copy()
    reads, drops = [], []
    attempts, phase, removed = n+1, 1, 7
    for _ in range(steps):
        if not items: break
        key, tag = items.pop()
        reads.append((key,tag))
        tag ^= 256
        if mode == 3:
            items.append((key,tag))
            phase = 2
            break
        if mode == 0 or mode == 2 and tag & 1:
            items.append((key,tag))
            continue
        removed = fold(removed,tag)
        if mode == 4:
            slot = attempts
            attempts += 1
            if slot == deny:
                drops.append((key,tag))
                phase = 4
                break
            items.append((slot,tag+1024))
        drops.append((key,tag))
    h = 7
    for v in (phase,len(reads),removed,len(items),n+2):
        h=fold(h,v)
    for _,tag in reversed(items): h=fold(h,tag)
    return 1,h,attempts,reads,[k for k,_ in items],drops+items[::-1]


def tape(rows):
    return ''.join(' '.join(map(str,r))+'\n' for r in rows)


def pairs(s):
    return [tuple(map(int,w.split(','))) for w in s.split()]


def negatives(bins, out):
    module = os.path.relpath(CORE/'std/vector_pop_if.vive',out)
    fixtures = {
        'held-vector': ('live read span or reference', '''proc bad in vec:Vector<word> ok = err =
  locals r:ref<word> d:VectorPopIf<word> item:word
  buffer.borrow r vec 0 else empty
  call vector_pop_if<word> vec d item -> bad bad
bad:
  fault
empty:
  return ok
end'''),
        'abandoned-decision': ('no implicit disposer', '''proc bad in d:VectorPopIf<word> ok - err -
  drop d
  return ok
end'''),
        'forge-decision': ('private to its module', '''proc bad in vec:Vector<word> d?:VectorPopIf<word> ok d err vec
  pack d vec
  return ok
end'''),
        'open-decision': ('private to its module', '''proc bad in d:VectorPopIf<word> vec?:Vector<word> ok vec err d
  unpack d vec
  return ok
end'''),
        'unsettled-item': ('no implicit disposer', '''resource Duty x:owner
proc bad in vec:Vector<Duty> ok = err =
  locals d:VectorPopIf<Duty> held:Duty
  call vector_pop_if<Duty> vec d held else empty
  call vector_pop_if_remove<Duty> d vec -> settle settle
settle:
  drop held
empty:
  return ok
end''')}
    for name,(reason,source) in fixtures.items():
        p=out/(name+'.vive');p.write_text('import '+module+'\n'+source+'\n')
        r=sp.run([bins/'vive','check',p],text=True,capture_output=True)
        (out/(name+'.stderr')).write_text(r.stderr)
        assert r.returncode==1 and reason in r.stderr,(name,r.stderr)
    return list(fixtures)


def run(out, issuer):
    out.mkdir()
    bins=issuer/'.lake/build/bin'
    source=HERE/'trace.vive'
    (out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',source]))
    unit=sp.check_output([bins/'nativeC','export',source,'pop_trace','vive_pop'],text=True)
    name=sp.check_output(['lean','--run',HERE.parent/'slice-match/query-only/Worker.lean',source,'pop_trace','mutate'],text=True).strip()
    observed,count=re.subn(rf'(static inline (?:bool|int) {name}\(vv_owner \*restrict a0,[^\n]+\) \{{)',
                           r'\1\n  record_mutate(a0);',unit)
    assert count==1,name
    for role,code in [('pristine',unit),('observed',observed)]:
        d=out/role;d.mkdir();(d/'unit.c').write_text(code)
        flags=['-DPRISTINE'] if role=='pristine' else []
        sp.run([os.environ['CC'],'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                *flags,'-I',CORE/'runtime','-I',d,HERE/'host.c','-o',d/'native'],check=True)
    sp.run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'],check=True)
    cases=list(product((0,1,2,5,9,17,31),range(5),(0,1,2,5),range(2)))
    stock=sp.check_output([out/'stock'],input=tape(cases),text=True);(out/'stock.tsv').write_text(stock)
    for c,row in zip(cases,stock.splitlines(),strict=True):
        h,reads,kept,drops=row.split('|')
        _,expected,_,visits,survivors,events=model(c,-1)
        assert (int(h),pairs(reads),list(map(int,kept.split())),pairs(drops))==(expected,visits,survivors,events),(c,row)
    trials=[(*c,d) for c in cases for d in [-1,*range(model(c,-1)[2]+1)]]
    (out/'cases.tsv').write_text(tape(trials))
    streams=[]
    for arm in ('pristine','observed'):
        rows=sp.check_output([out/arm/'native'],input=tape(trials),text=True)
        (out/(arm+'.tsv')).write_text(rows);streams.append(rows.splitlines())
    addresses=denials=refills=0;refs=[]
    for ix,((*case,d),plain,seen) in enumerate(zip(trials,*streams,strict=True)):
        ok,h,attempts,visits,kept,events=model(case,d)
        reads,survivors,physical=seen.split('|');status,value,count,*drops=physical.split()
        assert plain=='|'+survivors+'|'+physical,(case,d,seen,plain)
        assert (int(status),int(value),int(count))==(ok,h,attempts),(case,d,physical,h)
        assert pairs(reads)==visits and list(map(int,survivors.split()))==kept,(case,d,seen)
        assert pairs(' '.join(drops))==[(k,16,tag) for k,tag in events],(case,d,seen,events)
        addresses+=len(visits);denials+=not ok
        refills+=int(case[1]==4 and d>case[0] and d<model(case,-1)[2])
        if ix%71==0 or case[:3]==[2,4,5] and case[3]==1:
            flags=[] if d<0 else ['--deny-allocation',str(d)]
            ans=json.loads(sp.check_output([bins/'nativeC','reference',source,'pop_trace',*map(str,case),*flags]))
            assert ans==dict(status='ok' if ok else 'err',result=h if ok else None),(case,d,ans)
            refs.append(dict(case=[*case,d],result=ans))
    (out/'reference.json').write_text(json.dumps(refs)+'\n')
    result=dict(source=sp.check_output(['git','-C',CORE,'rev-parse','HEAD'],text=True).strip(),rust=len(cases),
                allocation_histories=len(trials),original_tail_visits=addresses,setup_refusals=denials,
                held_refill_refusals=refills,reference=len(refs),static_refusals=negatives(bins,out))
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result)


if __name__=='__main__':
    run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
