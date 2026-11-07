"""Compare both adjacent decision forms, interruptions and allocation failures with safe Rust."""
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
from host_oracle import run_lean
from vector_replay import replay, schedule

CORE = HERE.parents[1]
MASK = 2**64-1


def fold(h, value):
    return (33*h+value)&MASK


def model(case, denied):
    n, shape, method, rule, stop = case
    items = [[i+1,(i,0,(i//2)&3,i&1)[shape]] for i in range(n)]
    if 0 <= denied <= n:
        return 0,0,denied+1,[],[],items[:max(0,denied-1)][::-1]
    kept = items[:1]
    visits, drops = [], []
    calls, phase = 0,1

    def touch(item):
        tag = item[1]
        visits.append((item[0],tag))
        item[1] += 256
        step = len(visits)
        return (step,0,tag&3,(tag^step)&3,tag&3)[rule]

    for i in range(1,n):
        later, earlier = items[i], kept[-1]
        calls += 1
        a = touch(later)
        if len(visits) == stop:
            phase = 2
            kept.extend(items[i:])
            break
        calls += method
        b = touch(earlier)
        if len(visits) == stop:
            phase = 2
            kept.extend(items[i:])
            break
        if a == ((b+1)&3 if rule==4 else b):
            drops.append(later)
        else:
            kept.append(later)
    h = 7
    for v in (phase,calls,len(visits),len(kept),n+2):
        h = fold(h,v)
    for _,tag in reversed(kept):
        h = fold(h,tag)
    return 1,h,n+1,visits,[k for k,_ in kept],drops+kept[::-1]


def pairs(s):
    return [tuple(map(int,x.split(','))) for x in s.split()]


def negative_cases(bins,out):
    module = os.path.relpath(CORE/'std/vector_dedup_by.vive',out)
    fixtures = {
        'forged-pair': ('private to its module', '''proc bad in c:compact<word> p?:VectorDedupPair<word> ok p err c
  pack p c
  return ok
end'''),
        'opened-scan': ('private to its module', '''proc bad in s:VectorDedupBy<word> c?:compact<word> a?:word ok c a err s
  unpack s c a
  return ok
end'''),
        'unsettled-pair': ('no implicit disposer', '''proc bad in p:VectorDedupPair<word> ok - err -
  drop p
  return ok
end'''),
        'borrowed-source': ('live read span or reference', '''proc bad in v:Vector<word> ok = err =
  locals s:VectorDedupBy<word> r:ref<word> observed:word
  buffer.borrow r v 0 else empty
  call vector_dedup_by<word> v s else empty
  ref.eq observed r r
  call vector_dedup_finish<word> s v ?
empty:
  return ok
end'''),
        'unsettled-duplicate': ('no implicit disposer', '''resource Duty x:owner
proc bad in p:VectorDedupPair<Duty> late:Duty early:Duty s?:VectorDedupBy<Duty> ok s err p late early
  call vector_dedup_same<Duty> p early s -> abandon abandon
abandon:
  drop late
  return ok
end''')}
    for name,(reason,fixture) in fixtures.items():
        path=out/(name+'.vive')
        path.write_text('import '+module+'\n'+fixture+'\n')
        proc=sp.run([bins/'vive','check',path],capture_output=True,text=True)
        (out/(name+'.stderr')).write_text(proc.stderr)
        assert proc.returncode==1 and reason in proc.stderr,(name,proc.stderr)
    return list(fixtures)


def run(out,issuer):
    out.mkdir()
    bins=issuer/'.lake/build/bin'
    source=HERE/'trace.vive'
    (out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',source]))
    code=sp.check_output([bins/'nativeC','export',source,'dedup_trace','vive_dedup'],text=True)
    worker=run_lean(issuer, HERE.parent / 'slice-match/query-only/Worker.lean', source, 'dedup_trace', 'touch')
    observed,count=re.subn(rf'(static inline (?:bool|int) {worker}\(vv_owner \*restrict a0,[^\n]+\) \{{)',
                           r'\1\n  record_touch(a0);',code)
    assert count==1,worker
    for role,unit in [('pristine',code),('observed',observed)]:
        d=out/role;d.mkdir();(d/'unit.c').write_text(unit)
        flags=['-DPRISTINE'] if role=='pristine' else []
        sp.run([os.environ.get('CC','clang-18'),'-std=c11','-O2','-fsanitize=address,undefined',
                '-fno-sanitize-recover=all',*flags,'-I',CORE/'runtime','-I',d,HERE/'host.c','-o',d/'native'],check=True)
    sp.run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'],check=True)
    cases=list(product((0,1,2,5,9,17,31),range(4),range(2),range(4),(0,1,2,3,4,7,14,31,61)))
    cases.extend(product((2,5,9,17),range(4),(0,),(4,),(0,1,2,3,7)))
    stock = replay([out/'stock'], schedule(out/'stock.inputs', cases), out/'stock.tsv').read_text()
    for case,row in zip(cases,stock.splitlines(),strict=True):
        h,reads,ids,drops=row.split('|')
        _,value,_,visits,kept,events=model(case,-1)
        assert (int(h),pairs(reads),list(map(int,ids.split())),pairs(drops))==(value,visits,kept,list(map(tuple,events))),(case,row,events)
    trials=[(*c,-1) for c in cases]
    # Every setup allocation can refuse, before any comparator sees an owner.
    trials += [(*c,d) for c in cases if c[2:]==(0,2,0) for d in range(c[0]+2)]
    direct_inputs = schedule(out/'cases.tsv', trials)
    # Modes 2 and 3 drive the public cursor instead of the direct callbacks.
    cursor_trials = [(n, shape, method + 2, rule, stop, denied)
                     for n, shape, method, rule, stop, denied in trials]
    cursor_inputs = schedule(out/'cursor.inputs', cursor_trials)
    streams=[]
    for role in ('pristine','observed'):
        rows = replay([out/role/'native'], direct_inputs, out/(role+'.tsv')).read_text()
        streams.append(rows.splitlines())
        cursor = replay([out/role/'native'], cursor_inputs, out/('cursor-'+role+'.tsv')).read_text()
        assert cursor == rows, role
    visits_total=refusals=interruptions=0;refs=[]
    for index,((*case,d),plain,seen) in enumerate(zip(trials,*streams,strict=True)):
        ok,h,attempts,visits,kept,events=model(case,d)
        reads,ids,physical=seen.split('|')
        status,value,count,*drops=physical.split()
        assert plain=='|'+ids+'|'+physical,(case,d,seen,plain)
        assert (int(status),int(value),int(count))==(ok,h,attempts),(case,d,seen,h)
        assert pairs(reads)==visits and list(map(int,ids.split()))==kept,(case,d,seen)
        assert pairs(' '.join(drops))==[(k,16,t) for k,t in events],(case,d,seen,events)
        visits_total+=len(visits);refusals+=not ok
        interruptions+=bool(ok and case[-1] and len(visits)==case[-1])
        if index%47==0 or d==case[0] and case[1]==2:
            flags=[] if d<0 else ['--deny-allocation',str(d)]
            ans=json.loads(sp.check_output([bins/'nativeC','reference',source,'dedup_trace',*map(str,case),*flags]))
            assert ans==dict(status='ok' if ok else 'err',result=h if ok else None),(case,d,ans)
            cursor = cursor_trials[index][:-1]
            cursor_ans = json.loads(sp.check_output([bins/'nativeC', 'reference', source,
                                                     'dedup_trace', *map(str, cursor), *flags]))
            assert cursor_ans == ans, (cursor, d, cursor_ans, ans)
            refs.append(dict(case=[*case,d],result=ans))
    (out/'reference.json').write_text(json.dumps(refs)+'\n')
    result=dict(source=sp.check_output(['git','-C',CORE,'rev-parse','HEAD'],text=True).strip(),
                rust=len(cases),native_histories=len(trials),cursor_histories=len(cursor_trials),original_mutable_visits=visits_total,
                interruptions=interruptions,setup_refusals=refusals,reference=len(refs),
                static_refusals=negative_cases(bins,out))
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result)


if __name__=='__main__':
    run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
