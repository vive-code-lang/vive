"""Compare the Rust round trip and observe the original storage and owners on every selected allocation exit."""
from itertools import product
import gzip
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
SOURCE=HERE/'trace.vive'
MASK=(1<<64)-1


def model(case, denied):
    n,spare,refill,base=case
    calls=0
    items=[]
    h=7
    def alloc():
        nonlocal calls
        i=calls;calls+=1
        return None if i==denied else i
    def fold(x):
        nonlocal h
        h=(33*h+x)&MASK
    def scan(phase):
        fold(phase);fold(len(items))
        for _,_,tag in items:fold(tag)
    def finish(ok):
        events=list(reversed(items))
        if ok:
            for _,_,tag in events:fold(tag)
        return int(ok),h if ok else 0,calls,events
    if n+spare and alloc() is None:return finish(False)
    for i in range(n):
        ident=alloc()
        if ident is None:return finish(False)
        items.append((ident,16,(base+i)&MASK))
    fold(n+spare);scan(0)
    if n and spare and alloc() is None:
        fold(n+spare);scan(3)
        return finish(True)
    scan(1);fold(n);scan(2)
    if refill:
        ident=alloc()
        if ident is None:return finish(False)
        items.append((ident,16,(base+n+1000)&MASK))
        if alloc() is None:return finish(False)
    return finish(True)


def tape(rows):return ''.join(' '.join(map(str,c))+'\n' for c in rows)


def static_refusals(out,bins):
    bodies=[
        ('held-boxed-view','live read span or reference',
         'proc wrong in boxed:BoxedSlice<BoxDuty> vec?:Vector<BoxDuty> ok vec err boxed\n'
         '  locals root:ref<BoxedSlice<BoxDuty>> view:slice<BoxDuty>\n  ref.local root boxed\n'
         '  call boxed_slice_view<BoxDuty> root view else absent\n  call boxed_slice_into_vec<BoxDuty> boxed vec -> done done\n'
         'done:\n  drop view\n  drop root\n  return ok\nabsent:\n  drop root\n  return err\nend\n'),
        ('private-backing','private to its module',
         'proc wrong in boxed:ref<BoxedSlice<word>> n?:word ok = n err =\n'
         '  locals data:ref<Vector<word>>\n  ref.field data boxed data\n  buffer.len n data\n  drop data\n  return ok\nend\n'),
        ('unsettled-duty','no implicit disposer',
         'proc wrong in boxed:BoxedSlice<BoxDuty> ok - err -\n  drop boxed\n  return ok\nend\n')]
    records=[]
    for name,reason,body in bodies:
        f=out/(name+'.vive');f.write_text('import '+os.path.relpath(SOURCE,out)+'\n'+body)
        run=sp.run([bins/'vive','check',f],capture_output=True,text=True)
        (out/(name+'.stderr')).write_text(run.stderr)
        assert run.returncode==1 and reason in run.stderr,(name,run.stderr)
        records.append(dict(case=name,status=run.returncode,diagnostic=run.stderr.strip()))
    return records


def main(out,issuer):
    out.mkdir()
    bins=(issuer/'.lake/build/bin').resolve()
    head=sp.check_output(['git','-C',issuer,'rev-parse','HEAD'],text=True).strip()
    resolved={name:dict(path=str((bins/name).resolve()),device=(bins/name).stat().st_dev,inode=(bins/name).stat().st_ino) for name in ('vive','nativeC')}
    (out/'issuer.json').write_text(json.dumps(dict(head=head,tools=resolved),indent=2)+'\n')
    (out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',SOURCE]))
    unit=sp.check_output([bins/'nativeC','export',SOURCE,'boxed_round_trip','vive_boxed'],text=True)
    (out/'pristine.c').write_text(unit)
    sym=sp.check_output(['lean','--run',HERE.parent/'slice-match/query-only/Worker.lean',SOURCE,'boxed_round_trip','scan'],text=True).strip()
    ty=re.search(r'typedef struct \{\n  vv_owner f0;\n\} (vv_type_\d+);',unit)[1]
    header=f'\n#define DUTY_RECORD {ty}\n#include "observe.inc"\n'
    unit=unit.replace('\nstatic inline bool vv_p_0(',header+'\nstatic inline bool vv_p_0(',1)
    unit,n=re.subn(r'(static inline bool '+sym+r'\([^\n]+\) \{)',r'\1\n  observe_slice(*a1, (*a0).data, (*a0).len);',unit)
    assert n==1
    (out/'observed.c').write_text(unit)
    for name,extra in [('native',[]),('trace',['-DOBSERVE'])]:
        sp.run([os.environ['CC'],'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                *extra,'-I',CORE/'runtime','-I',out,'-I',HERE,HERE/'host.c','-o',out/name],check=True)
    rust=os.environ['RUSTC']
    assert sp.check_output([rust,'--version'],text=True).startswith('rustc 1.88.0 ')
    sp.run([rust,'--edition=2021','-O',HERE/'stock.rs','-o',out/'rust'],check=True)
    cases=[(n,spare,refill,base) for n in (0,1,2,4,17,65,257,4096)
           for spare,refill,base in product(sorted({0,1,7,n+3}),(0,1),(0,MASK-17))]
    data=tape(cases)
    (out/'cases.tsv').write_text(data)
    gold=sp.check_output([out/'rust'],input=data,text=True).splitlines()
    original=sp.check_output([out/'native'],input=tape([(*c,-1) for c in cases]),text=True).splitlines()
    (out/'rust.tsv').write_text('\n'.join(gold)+'\n')
    (out/'native.tsv').write_text('\n'.join(original)+'\n')
    refs=[];histories=shrinks=failures=0
    with gzip.open(out/'histories.tsv.gz','wt',compresslevel=2) as journal:
        for c,stock,native in zip(cases,gold,original,strict=True):
            ok,h,calls,_=model(c,-1);assert ok==1 and int(stock)==h and native==f'1 {h}',(c,stock,native,h)
            size,spare,_,_=c;before=int(size+spare>0)+size
            ds=range(0 if size<=65 else before,calls+1)
            rows=sp.check_output([out/'trace'],input=tape([(*c,d) for d in ds]),text=True).splitlines()
            for d,row in zip(ds,rows,strict=True):
                marks,events=row.split('|');phase,start,box,back=map(int,marks.split())
                fields=events.split();ok,h,attempts,release=model(c,d)
                assert list(map(int,fields[:3]))==[ok,h,attempts] and [tuple(map(int,e.split(','))) for e in fields[3:]]==release,(c,d,row[:240])
                if d<before:assert phase==0
                elif size and spare and d==before:assert phase==9 and start==before;failures+=1
                else:assert phase==7 and start==before and box==back==before+int(bool(size and spare))
                if d==calls and size and spare:shrinks+=1
                print(*c,d,row,sep='\t',file=journal);histories+=1
                if size in (0,2,17) and spare in (0,7) and c[2:]==(1,0) and d in (0,before,calls-1,calls):
                    ref=json.loads(sp.check_output([bins/'nativeC','reference',SOURCE,'boxed_round_trip',*map(str,c),'--deny-allocation',str(d),'--fuel','8000000']))
                    assert ref==dict(status='ok' if ok else 'err',result=h if ok else None),(c,d,ref)
                    refs.append(dict(case=c,denied=d,result=ref))
    (out/'reference.json').write_text(json.dumps(refs,indent=2)+'\n')
    refused=static_refusals(out,bins)
    summary=dict(issuer=head,typed_refusals=refused,stock_cases=len(cases),histories=histories,reference=len(refs),observed_nonempty_shrinks=shrinks,
                 original_buffer_restored_on_refusal=failures)
    (out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary)


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
