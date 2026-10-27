"""Check occupied-key recovery, vacant cancellation/insertion and physical settlement."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/'.lake/build/bin'
MASK=(1<<64)-1
SOURCE=HERE/'keys.vive'


def history(n,queries):
    tree={k:(k+100,k,k+200) for k in range(n)}
    h=7
    released=[]

    def see(x):
        nonlocal h
        h=(33*h+x)&MASK

    def finish(rank,tag):
        see(rank)
        see(tag)
        released.append(tag&MASK)

    for q,mode in queries:
        candidate=(q+1000)&MASK
        if q in tree:
            key,val,vtag=tree[q]
            see(key)
            finish(q,candidate)
            if mode&1:
                finish(val,vtag)
                tree[q]=(key,(q+1)&MASK,(q+2000)&MASK)
        else:
            see(candidate)
            if mode&1:
                tree[q]=(candidate,(q+1)&MASK,(q+2000)&MASK)
            else:
                finish(q,candidate)
    for rank in sorted(tree):
        key,val,vtag=tree[rank]
        finish(rank,key)
        finish(val,vtag)
    return h,released


def expected(n,q,mode,shape):
    return history(n,[(q,mode)])


def native(exe,cases):
    raw=''.join(' '.join(map(str,case))+'\n' for case in cases)
    return sp.check_output([exe],input=raw,text=True).splitlines()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sanitize',action='store_true')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',SOURCE,'recovered_entry','vive_entry_probe']))
        cc=os.getenv('CC','cc')
        flags=['-O2','-std=c11','-I',CORE/'runtime','-I',tmp]
        if args.sanitize:flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all']
        for exe,extra in [('native',[]),('trace',['-DTRACE'])]:
            sp.run([cc,*flags,*extra,HERE/'recover_host.c','-o',tmp/exe],check=True)
        sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',tmp/'rust'],check=True)
        cases=[(n,q,m,s) for n in (0,1,3,4,5,8,9,10,17,65,257)
               for q,m,s in product(sorted({0,n//2,max(0,n-1),n,n+3,MASK}),range(4),range(4))]
        c=native(tmp/'native',[(*v,-1) for v in cases])
        raw=''.join(' '.join(map(str,case))+'\n' for case in cases)
        rs=sp.check_output([tmp/'rust','recover'],input=raw,text=True).splitlines()
        one=sp.check_output([tmp/'rust','entry'],input=raw,text=True).splitlines()
        assert one==rs
        refs=0
        for i,(case,got,rust) in enumerate(zip(cases,c,rs,strict=True)):
            want,_=expected(*case)
            assert got==f'1 {want}' and int(rust)==want,(case,got,rust,want)
            if i%73==0:
                ref=json.loads(sp.check_output([BIN/'nativeC','reference',SOURCE,'recovered_entry',*map(str,case),'--fuel','5000000']))
                assert ref==dict(status='ok',result=want);refs+=1
        trials=0;rescued=0;rejected=0
        for n in (0,4,5,9,16):
            for q,mode,shape in product(sorted({n//2,n+2}),(0,1,3),(0,3)):
                case=(n,q,mode,shape)
                baseline=native(tmp/'trace',[(*case,-1)])[0].split()
                want,tags=expected(*case)
                assert list(map(int,baseline[:2]))==[1,want]
                assert [int(x.split(',')[2]) for x in baseline[3:]]==tags
                attempts=int(baseline[2])
                rows=native(tmp/'trace',[(*case,i) for i in range(attempts+1)])
                for deny,line in enumerate(rows):
                    ok,digest,calls,*events=line.split()
                    events=[tuple(map(int,x.split(','))) for x in events]
                    ids=[e[0] for e in events]
                    assert len(ids)==len(set(ids)) and deny not in ids and all(b==8 for _,b,_ in events)
                    if deny==attempts:
                        assert line.split()==baseline
                    elif ok=='1':
                        assert mode&2 and q>=n and int(digest)==want and int(calls)>attempts
                        rescued+=1
                    else:
                        assert ok=='0' and digest=='0';rejected+=1
                    if deny in (0,attempts-1) and n in (0,4,9):
                        ref=json.loads(sp.check_output([BIN/'nativeC','reference',SOURCE,'recovered_entry',
                                         *map(str,case),'--deny-allocation',str(deny)]))
                        assert ref==dict(status='ok' if ok=='1' else 'err',result=int(digest) if ok=='1' else None)
                        refs+=1
                trials+=len(rows)
        assert rescued and rejected
        bad=tmp/'unsettled.vive'
        bad.write_text(f'import {os.path.relpath(SOURCE,tmp)}\n'+
            'proc bad in map:BTreeMap<Scheduled,word> key:Scheduled ok - err -\n'
            '  locals occupied:BTreeOccupied<Scheduled,word> val:word vacant:BTreeVacant<Scheduled,word>\n'
            '  call btree_entry_recover_key<Scheduled,word> map key occupied val vacant else missing\n'
            '  drop key\n  fault\nmissing:\n  fault\nend\n')
        res=sp.run([BIN/'vive','check',bad],capture_output=True,text=True)
        assert res.returncode and "no implicit disposer" in res.stdout+res.stderr and ":5:" in res.stdout+res.stderr,(res.stdout,res.stderr)

    print(f'{len(cases)} native/Rust/sorted recovery histories, {refs} Reference, {trials} allocator histories including {rescued} restored inserts and {rejected} refusals')


if __name__=='__main__':
    main()
