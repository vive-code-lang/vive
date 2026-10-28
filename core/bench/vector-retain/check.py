"""Check stable order, original predicate addresses and exact settlement against Vec::retain."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/'.lake/build/bin'
MAX=(1<<64)-1


def checked_refusals(out):
    lib=os.path.relpath(CORE/'std/vector_retain.vive',out)
    cases=[('borrowed', '''proc bad in scan:VectorRetain<owner> ok = err =
  locals view:ref<VectorRetain<owner>> item:ref<owner>
  ref.local view scan
  call vector_retain_probe<owner> view item else empty
  call vector_retain_keep<owner> scan -> live live
live:
  drop item
empty:
  drop view
  return ok
end''','has a live read span or reference'),
           ('abandoned', '''proc bad in scan:VectorRetain<word> ok - err -
  drop scan
  return ok
end''','no implicit disposer')]
    for name,body,message in cases:
        path=out/(name+'.vive');path.write_text('import '+lib+'\n'+body+'\n')
        p=sp.run([BIN/'vive','check',path],capture_output=True,text=True)
        (out/(name+'.stderr')).write_text(p.stderr)
        assert p.returncode==1 and message in p.stderr,(name,p.stderr)


def run(exe,rows):
    tape=''.join(' '.join(map(str,row))+'\n' for row in rows)
    return sp.check_output([exe],input=tape,text=True).splitlines()


def ints(s):
    return list(map(int,s.split(','))) if s else []


def model(n,shape,limit,mode):
    tags=[i if shape==0 else n-i-1 if shape==1 else i&3 for i in range(n)]
    survivors=[]; drops=[]; prior=[]
    for i,tag in enumerate(tags):
        if i<limit:
            prior.append(len(drops))
            if not (True,False,tag&1==0,(tag+i)&3!=0)[mode]:
                drops.append(i+1);continue
        survivors.append(i+1)
    h=7
    for word in [n,n+2,len(survivors),n+2,*(tags[i-1] for i in reversed(survivors))]:
        h=(33*h+word)&MAX
    return h,survivors,prior,[(i,16,tags[i-1]) for i in [*drops,*reversed(survivors)]]


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--out',type=Path,required=True)
    out=parser.parse_args().out.resolve();out.mkdir(parents=True); source=HERE/'probe.vive'
    checked=sp.check_output([BIN/'vive','check',source],text=True);(out/'checked.stdout').write_text(checked)
    unit=sp.check_output([BIN/'nativeC','export',source,'vector_trace','vive_retain'],text=True)
    name=sp.check_output(['lean','--run',HERE.parent/'slice-match/query-only/Worker.lean',source,'vector_trace','decide'],text=True).strip()
    pattern=rf'(static inline bool {name}\(const vv_ref_[0-9]+ \*restrict a0,[^\n]*\) \{{)'
    observed,count=re.subn(pattern,r'\1\n  predicate_site(*a0);',unit);assert count==1,name
    cc=os.getenv('CC','clang')
    for arm,code in [('pristine',unit),('observed',observed)]:
        sub=out/arm;sub.mkdir();(sub/'unit.c').write_text(code)
        flags=['-DPRISTINE'] if arm=='pristine' else []
        sp.run([cc,'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',*flags,
                '-I',CORE/'runtime','-I',sub,HERE/'audit.c','-o',sub/'native'],check=True)
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',out/'stock'],check=True)
    cases=[(n,s,l,m) for n in (0,1,2,3,7,16,31) for s,l,m in product(range(3),sorted({0,1,3,n//2,n,n+1,MAX}),range(4))]
    trials=[(*c,-1) for c in cases]+[(n,2,n,3,d) for n in (0,7,16) for d in range(n+2)]
    stock=run(out/'stock',cases); (out/'stock.tsv').write_text('\n'.join(stock)+'\n')
    for c,s in zip(cases,stock,strict=True): assert int(s)==model(*c)[0],(c,s)
    outcomes={arm:run(out/arm/'native',trials) for arm in ('pristine','observed')}
    for arm,data in outcomes.items(): (out/(arm+'.tsv')).write_text('\n'.join(data)+'\n')
    (out/'cases.tsv').write_text(''.join(' '.join(map(str,c))+'\n' for c in trials))
    refs=[];addresses=refusals=0
    for i,(case,plain,seen) in enumerate(zip(trials,outcomes['pristine'],outcomes['observed'],strict=True)):
        n,shape,limit,mode,deny=case; reads,kept,physical=seen.split('|');p_reads,p_kept,p_physical=plain.split('|')
        assert not p_reads and (p_kept,p_physical)==(kept,physical),(case,plain,seen)
        ok,digest,attempts,*raw=physical.split();events=[tuple(map(int,e.split(','))) for e in raw]
        h,survivors,prior,all_events=model(n,shape,limit,mode)
        valid=not 0<=deny<=n
        if valid:
            assert (int(ok),int(digest),int(attempts))==(1,h,n+1),(case,seen)
            assert ints(reads)==prior and ints(kept)==survivors and events==all_events,(case,seen)
            addresses+=len(prior)
        else:
            assert (int(ok),int(digest),int(attempts))==(0,0,deny+1) and not reads and not kept,(case,seen)
            assert sorted(events)==sorted(e for e in all_events if e[0]<deny),(case,events)
            refusals+=1
        if i%29==0 or deny>=0 and n==7:
            options=[] if deny<0 else ['--deny-allocation',str(deny)]
            ref=json.loads(sp.check_output([BIN/'nativeC','reference',source,'vector_trace',*map(str,case[:4]),*options]))
            assert ref==dict(status='ok' if valid else 'err',result=h if valid else None),(case,ref)
            refs.append(dict(case=case,output=ref))
    (out/'reference.json').write_text(json.dumps(refs)+'\n')
    checked_refusals(out)
    result=dict(stock=len(stock),trials=len(trials),original_predicate_addresses=addresses,refusals=refusals,references=len(refs),static_refusals=2)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(result)


if __name__=='__main__': main()
