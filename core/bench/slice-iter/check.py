"""Check slice iterator advancement, borrowed elements, interval origins and refusal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/'.lake/build/bin'
MASK=2**64-1

def run(exe,rows,*args):
    return sp.check_output([exe,*args],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True).splitlines()

def negative(tmp):
    lib=os.path.relpath(CORE/'std/slice_iter.vive',tmp)
    base='proc bad in data:slice<word> other:slice<word> ok = err =\n  locals it:SliceIter<word>@data item:ref<word>\n  call slice_iter<word> data it else fail\n'
    local='proc bad in vec:Vector<word> n:word ok = err =\n  locals data:slice<word> it:SliceIter<word>@data item:ref<word>\n  slice.open data vec 0 n else no_view\n  call slice_iter<word> data it else no_iter\n'
    exits='\nno_view:\n  fault\nno_iter:\n  fault'
    cases=[
        (base+'  call slice_iter_next<word> other it item -> fail fail','different view'),
        (local+'  drop data\n  fault'+exits,'live read span or reference'),
        (local+'  call slice_iter_next<word> data it item else fail\n  drop it\n  drop data\n  fault'+exits,'live read span or reference'),
        ('proc bad in data:slice<word> low:word high:word it?:SliceIter<word>@data ok data it err data low high\n  pack it low high\n  return ok','private'),
    ]
    for text,expected in cases:
        p=tmp/'bad.vive';p.write_text('import '+lib+'\n'+text+'\nfail:\n  fault\nend\n')
        result=sp.run([BIN/'vive','check',p],text=True,capture_output=True)
        assert result.returncode==1 and expected in result.stderr,(expected,result.stderr)
    return len(cases)

def check(tmp,sanitize,resolver):
    bad=negative(tmp)
    stock=tmp/'stock'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',stock],check=True)
    original=sp.check_output([BIN/'nativeC','export',HERE/'probe.vive','iter_trace','vive_iter'],text=True)
    symbol=sp.check_output(['lean','--run',resolver,HERE/'probe.vive','iter_trace','read_borrow'],text=True).strip()
    signature=rf'(static inline bool {symbol}\(const vv_ref_[0-9]+ \*restrict a0,[^\n]*\) \{{)'
    observed,count=re.subn(signature,r'\1\n  observe_returned(*a0);',original)
    assert count==1,(symbol,signature)
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    for label,code in [('normal',original),('observed',observed)]:
        (tmp/'unit.c').write_text(code)
        sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',tmp/label],check=True)
    focus={(8,1,6,7,1),(8,0,8,MASK,3),(8,2,5,1,2)}
    cases=sorted(focus|{(n,f,k,j,mode) for n in (0,1,3,8,17) for f,k,j,mode in product(
        {0,1,n//2,n,MASK},{0,1,n//2,n,n+1,MASK},{0,1,2,n//2,n,n+1,MASK},range(4))})
    outcomes=dict(zip(cases,run(stock,cases),strict=True))
    trials=[(*case,-1) for case in cases]
    for case in sorted(focus):
        trials.extend((*case,d) for d in range(10))
    results=run(tmp/'observed',trials);pristine=run(tmp/'normal',trials)
    refs=0
    for i,case in enumerate(trials):
        n,f,k,skip,mode,deny=case
        normal,views=pristine[2*i:2*i+2]
        value,physical=results[2*i:2*i+2]
        assert normal==value and physical.split('|')[0]==views.split('|')[0],case
        ok,h,attempts,*events=value.split();ids=[tuple(map(int,t.split(','))) for t in events]
        failed=0<=deny<=n and n>0
        if failed:
            assert int(ok)==0 and int(h)==0 and int(attempts)==deny+1 and physical=='|',case
        else:
            expected,windows,tags=outcomes[case[:-1]].split('|')
            assert int(ok)==1 and h==expected and physical==windows+'|'+tags,(case,value,physical,outcomes[case[:-1]])
        created=max(0,deny-1) if failed else n
        assert sorted(ids)==[(j+1,16,j) for j in range(created)],(case,ids)
        if i%97==0 or deny>=0:
            policy=['--deny-allocation',str(deny)] if deny>=0 else []
            ans=json.loads(sp.check_output([BIN/'nativeC','reference',HERE/'probe.vive','iter_trace',*map(str,case[:-1]),
                                           *policy,'--fuel','3000000']))
            assert ans==dict(status='err' if failed else 'ok',result=None if failed else int(h)),(case,ans)
            refs+=1
    views,reads=map(int,run(tmp/'observed',trials,'--summary')[0].split())
    print(len(cases),'stock;',len(trials),'pristine and observed native;',refs,'Reference;',bad,'type refusals;',views,'original views;',reads,'resident element borrows')
    held=tmp/'held'
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',HERE/'held.vive','held_trace','vive_shift']))
    sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
            HERE.parent/'vector-shifts/audit.c','-o',held],check=True)
    cases=list(product((0,1,MASK),(0,2,MASK),(0,1,2,MASK),(0,1)))
    stock_held=dict(zip(cases,run(stock,cases,'--held'),strict=True))
    trials=[(*case,d) for case in cases for d in (-1,0,1,2,3)]
    refs=0
    for i,(case,line) in enumerate(zip(trials,run(held,trials),strict=True)):
        a,b,skip,back,deny=case;selected=(a,b) if not back else (b,a)
        h=(7*33+(selected[skip] if skip<2 else 17))&MASK
        ok=deny<0 or deny>=3
        status,value,attempts,*events=line.split()
        assert int(stock_held[case[:-1]])==h and (int(status),int(value),int(attempts))==(ok,h if ok else 0,3 if ok else deny+1)
        actual=[tuple(map(int,t.split(','))) for t in events]
        assert actual==([(2,16,b),(1,16,a)] if ok else [(1,16,a)] if deny==2 else []),(case,actual)
        if i%11==0:
            policy=['--deny-allocation',str(deny)] if deny>=0 else []
            result=json.loads(sp.check_output([BIN/'nativeC','reference',HERE/'held.vive','held_trace',*map(str,case[:-1]),
                                               *policy,'--fuel','3000000']))
            assert result==dict(status='ok' if ok else 'err',result=h if ok else None),(case,result)
            refs+=1
    print(len(cases),'mandatory stock;',len(trials),'mandatory custody histories;',refs,'mandatory Reference')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--resolver',type=Path,default=CORE/'bench/slice-match/query-only/Worker.lean')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        check(Path(d).resolve(), args.sanitize, args.resolver)
