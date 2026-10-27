"""Compare independently advanced ordered-set position clones with stock Rust."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from check import CORE, HERE, MAX, NATIVE, SRC, outputs, result_keys


def expected(case):
    op=case[6]
    keys=result_keys((*case[:6],op%4,*case[7:]))
    if op>=4:
        h=7
        for i,key in enumerate(keys):
            for rank,tag in [key,*keys[i+1:i+1+case[8]],key]:
                h=(33*(33*h+rank)+tag)&MAX
        return h
    cut=min(case[-1],len(keys))
    prefix,tail=keys[:cut],keys[cut:]
    h=7
    words=[x for pair in prefix+tail[:1] for x in pair]
    words.extend([61,*(x for pair in tail for x in pair),62,
                  *(x for pair in tail[1:]+tail[:1] for x in pair)])
    for x in words:
        h=(33*h+x)&MAX
    return h


def check_roots(tmp):
    prologue='import storage\nimport '+os.path.relpath(CORE/'std/btree_set.vive',tmp)+'\n'
    source=prologue+'''proc check_clone in left:BTreeSet<word> right:BTreeSet<word> ok = err =
  locals a:ref<BTreeSet<word>> b:ref<BTreeSet<word>> pos:BTreeSetAlgebra<word>@a&b copy:BTreeSetAlgebra<word>@a&b
  ref.local a left
  ref.local b right
  call btree_set_union<word> a b pos else empty
  call btree_set_algebra_try_clone<word> a b pos copy else original
  drop pos
  drop copy
  jump empty
original:
  drop pos
empty:
  drop a
  drop b
  return ok
end
'''
    cases=[('valid',source,None),
           ('swapped',source.replace('try_clone<word> a b','try_clone<word> b a'),'different ordered pair'),
           ('weakened',source.replace('copy:BTreeSetAlgebra<word>@a&b','copy:BTreeSetAlgebra<word>@a|b'),'both exact views')]
    for name in ('a','b'):
        cases.append((name,source.replace('  drop copy',f'  drop {name}\n  drop copy'),'has a live read span or reference'))
    for label,program,error in cases:
        p=tmp/(label+'.vive');p.write_text(program)
        r=sp.run([NATIVE.parent/'vive','check',p],capture_output=True,text=True)
        if error:assert r.returncode!=0 and error in r.stdout+r.stderr,(label,r.stdout,r.stderr)
        else:assert r.returncode==0,(label,r.stdout,r.stderr)


def check(tmp,sanitize):
    check_roots(tmp)
    (tmp/'unit.c').write_bytes(sp.check_output([NATIVE,'export',SRC,'algebra_clone','vive_range']))
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    for name,extra in [('native',[]),('trace',['-DTRACE'])]:
        sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,*extra,'-I',tmp,'-I',CORE/'runtime',
                HERE.parent/'btree-bounds/range_host.c','-o',tmp/name],check=True)
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O',HERE/'stock.rs','-o',tmp/'stock'],check=True)
    layouts=[(0,0,0,0,1,1),(0,11,2,1,1,2),(17,0,2,1,2,1),(1,1,7,7,1,1),
             (19,19,0,0,1,1),(21,19,0,1,2,2),(21,19,0,39,2,2),(23,19,0,44,2,1),
             (37,11,1,2,2,3),(32,2,0,9,1,9),(2,32,9,0,9,1),(65,3,MAX-9,MAX-2,1,2),
             (257,131,5,2,1,3),(131,257,2,5,3,1)]
    cases=[(*layout,op,flags,limit) for layout in layouts for op,flags,limit in
           product(range(4),(0,1,2,3,4,7),(0,1,4,9,127,513))]
    cases.extend((*layout,op,flags,width) for layout in layouts[:10] for op,flags,width in
                 product(range(4,8),(0,3,4),(0,1,8)))
    raw=''.join(' '.join(map(str,case))+'\n' for case in cases)
    rust=sp.check_output([tmp/'stock','clone'],input=raw,text=True).splitlines()
    native=outputs(tmp/'native',[(*case,-1) for case in cases])
    refs=0
    for i,(case,got,stock) in enumerate(zip(cases,native,rust,strict=True)):
        want=expected(case)
        assert got==f'1 {want}' and int(stock)==want,(case,got,stock,want)
        if i%179==0:
            ref=json.loads(sp.check_output([NATIVE,'reference',SRC,'algebra_clone',*map(str,case),'--fuel','8000000']))
            assert ref==dict(status='ok',result=want);refs+=1

    trials=rescued=refused=0
    for n,m in [(0,0),(0,4),(5,5),(9,5),(17,1),(1,17)]:
        for op,limit in product(range(4),(0,2,20)):
            case=(n,m,0,1,2,2,op,0,limit)
            want=expected(case)
            base=outputs(tmp/'trace',[(*case,-1)])[0].split()
            assert list(map(int,base[:2]))==[1,want]
            count=int(base[2])
            groups=[]
            for retry in (0,8):
                query=(*case[:7],retry,limit)
                rows=outputs(tmp/'trace',[(*query,i) for i in range(count+1)])
                groups.append(rows)
                assert rows[-1].split()==base
                for i,line in enumerate(rows):
                    ok,h,_,*events=line.split()
                    ids=[int(e.split(',')[0]) for e in events]
                    assert len(ids)==len(set(ids)) and i not in ids
                    if ok=='1':assert int(h)==want
                    else:assert h=='0';refused+=1
                trials+=len(rows)
            for plain,retry in zip(*groups,strict=True):
                before,after=plain.split(),retry.split()
                if before[0]=='1':assert before==after
                elif after[0]=='1':
                    assert int(after[2])>count
                    rescued+=1
    assert rescued and refused
    print(f'{len(cases)} clone histories, {refs} Reference, {trials} allocation histories, {rescued} clone refusals recovered by retry, {refused} refused calls')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    with tempfile.TemporaryDirectory() as d:
        check(Path(d),p.parse_args().sanitize)
