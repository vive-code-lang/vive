"""Compare indexed swaps with Rust's real VecDeque, including mandatory owners in a wrapped ring."""
from itertools import product
from pathlib import Path
import json,os,re,subprocess as sp,sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
MASK=2**64-1


def rows():
    for cap in (0,1,2,4,8,16,32):
        for n in sorted({0,min(1,cap),cap//2,max(0,cap-1),cap}):
            for front in sorted({0,min(1,n),n//2,n}):
                pos=set(range(n)) if n<=7 else {0,1,n//2,n-1}
                pos.update((n,n+1,MASK))
                yield from ((cap,n,front,a,b) for a,b in product(sorted(pos),repeat=2))


def model(case,denied):
    cap,n,front,a,b=case
    base=int(cap!=0);count=base+n
    complete=denied<0 or denied>=count
    made=n if complete else max(0,denied-base)
    original=[]
    for i in range(made):
        if i<front:original.insert(0,i)
        else:original.append(i)
    valid=a<n and b<n
    if complete and valid:original[a],original[b]=original[b],original[a]
    h=11 if valid else 13
    for x in (cap,n):h=(33*h+x)&MASK
    for i in original:
        h=(33*h+i)&MASK;h=(33*h+(i&3))&MASK
    return complete,h if complete else 0,count if complete else denied+1,valid,original


def tape(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)


def observe(unit,name):
    rx=rf'(?m)^(static inline (bool|int) {name}\(([^)]+)\)) \{{'
    m=re.search(rx,unit);assert m and len(re.findall(rx,unit))==1,name
    signature,return_type,args=m.groups()
    parts=args.split(',');assert len(parts)==3 and 'a0' in parts[0]
    a,b=[('*' if '*' in p else '')+f'a{i}' for i,p in enumerate(parts[1:],1)]
    element=re.search(r'typedef struct\s*\{\s*uint64_t f0;\s*vv_owner f1;\s*\} (vv_type_\d+);',unit)
    assert element
    wrapper=(f'\n_Static_assert(sizeof({element[1]})==sizeof(struct resident), "resident width");\n'
             f'_Static_assert(offsetof({element[1]},f1)==offsetof(struct resident,box), "owner offset");\n'
             f'{signature} {{\n  snapshot(&a0->f0,a0->f1,{a},{b},false,false);\n'
             f'  {return_type} answer={name}_original(a0,a1,a2);\n'
             f'  snapshot(&a0->f0,a0->f1,{a},{b},true,answer==1);\n  return answer;\n}}\n')
    return unit[:m.start()]+m.group().replace(name,name+'_original')+unit[m.end():]+wrapper


def run(out,issuer):
    out.mkdir();bins=issuer/'.lake/build/bin';source=HERE/'resident_swap.vive'
    (out/'checked.stdout').write_bytes(sp.check_output([bins/'vive','check',source]))
    unit=sp.check_output([bins/'nativeC','export',source,'swap_trace','vive_swap'],text=True)
    name=sp.check_output(['lean','--run',HERE.parent/'slice-match/query-only/Worker.lean',source,'swap_trace','deque_swap'],text=True).strip()
    for role,code in [('pristine',unit),('observed',observe(unit,name))]:
        d=out/role;d.mkdir();(d/'unit.c').write_text(code)
        flags=['-DPRISTINE'] if role=='pristine' else []
        sp.run([os.environ.get('CC','clang-18'),'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                *flags,'-I',CORE/'runtime','-I',d,HERE/'resident_swap.c','-o',d/'native'],check=True)
    sp.run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'resident_swap.rs','-o',out/'stock'],check=True)
    cases=list(rows())
    stock=sp.check_output([out/'stock'],input=tape(cases),text=True);(out/'stock.tsv').write_text(stock)
    for case,row in zip(cases,stock.splitlines(),strict=True):
        _,h,_,valid,items=model(case,-1)
        assert row.split()==[str(h),str(valid).lower(),*[f'{i},{i&3}' for i in items]],(case,row,items)
    trials=[(*c,-1) for c in cases]
    trials += [(*c,d) for c in cases if c[3:]==(c[1],c[1]) for d in range(c[1]+int(c[0]!=0)+1)]
    tape_in=tape(trials);(out/'cases.tsv').write_text(tape_in)
    outcomes={}
    for arm in ('pristine','observed'):
        p=sp.run([out/arm/'native'],input=tape_in,text=True,capture_output=True)
        (out/(arm+'.stderr')).write_text(p.stderr)
        assert p.returncode==0,(arm,p.stderr[-1000:])
        (out/(arm+'.tsv')).write_text(p.stdout);outcomes[arm]=p.stdout
    assert outcomes['pristine']==outcomes['observed']
    wrapped,distinct,same,refused=map(int,(out/'observed.stderr').read_text().split())
    refs=[];owned=denials=0
    for index,((*case,d),row) in enumerate(zip(trials,outcomes['pristine'].splitlines(),strict=True)):
        ok,h,attempts,_,items=model(case,d)
        base=int(case[0]!=0)
        assert row.split()==[str(int(ok)),str(h),str(attempts),*[f'{i+base},16,{i&3}' for i in items]],(case,d,row)
        denials+=not ok;owned+=len(items) if ok else 0
        if index%83==0 or d==case[1] and case[0]==4:
            flags=[] if d<0 else ['--deny-allocation',str(d)]
            ans=json.loads(sp.check_output([bins/'nativeC','reference',source,'swap_trace',*map(str,case),*flags]))
            assert ans==dict(status='ok' if ok else 'err',result=h if ok else None),(case,d,ans)
            refs.append(dict(case=[*case,d],result=ans))
    (out/'reference.json').write_text(json.dumps(refs)+'\n')
    rel=os.path.relpath(CORE/'std/owned_deque.vive',out)
    bad=out/'borrowed-source.vive'
    bad.write_text('import '+rel+'\n'+'''proc bad in q:Deque<word> left:word right:word ok = err =
  locals r:ref<Deque<word>> item:ref<word>
  ref.local r q
  call deque_get<word> r left item else empty
  call deque_swap<word> q left right -> broken broken
broken:
  fault
empty:
  drop r
  return ok
end
''')
    p=sp.run([bins/'vive','check',bad],text=True,capture_output=True);(out/'borrowed-source.stderr').write_text(p.stderr)
    assert p.returncode==1 and 'live read span or reference' in p.stderr,p.stderr
    qual=dict(source=sp.check_output(['git','-C',CORE,'rev-parse','HEAD'],text=True).strip(),rust=len(cases),
              native_histories=len(trials),setup_denials=denials,wrapped=wrapped,distinct_swaps=distinct,self_swaps=same,
              refused_swaps=refused,retained_original_addresses=owned,reference=len(refs),negative='live ring loan')
    (out/'qualification.json').write_text(json.dumps(qual,indent=2)+'\n');print(qual)


if __name__=='__main__':
    run(*map(Path,sys.argv[1:]))
