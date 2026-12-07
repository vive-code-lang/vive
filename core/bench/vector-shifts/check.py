"""Exercise dense insertion, stable/swap removal, aliases and resource custody."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BINS=CORE/'.lake/build/bin'
SOURCE=HERE/'shift.vive'
MAX=2**64-1


def expected(n,spare,op,index,deny):
    calls=0
    h=0
    events=[]
    tokens={}
    items=[]

    def alloc():
        nonlocal calls
        allocation=calls
        calls+=1
        return allocation if allocation!=deny else None

    def add(id_):
        token=alloc()
        if token is None:return False
        tokens[id_]=token
        return True

    def settle(id_):
        nonlocal h
        events.append((tokens[id_],16,id_))
        h=((h*33+id_)*33+(id_^90)) & MAX

    def finish(ok):
        for id_ in reversed(items):settle(id_)
        return int(ok),h if ok else 0,calls,events

    cap=n+spare
    if cap and alloc() is None:return finish(False)
    for id_ in range(n):
        if not add(id_):return finish(False)
        items.append(id_)
    if op in (2,3):
        if index<n:
            h=1
            if op==3:items[index],items[-1]=items[-1],items[index]
            settle(items.pop(index if op==2 else -1))
    else:
        if not add(99):return finish(False)
        can_insert=index<=n
        if can_insert and n==cap:
            if op==1:can_insert=False
            elif alloc() is None:
                if op==4:
                    assert alloc() is not None
                    h=2
                else:can_insert=False
        if can_insert:
            items.insert(index,99)
            if h==0:h=1
        else:settle(99)
    return finish(True)


def cases():
    for n in (0,1,2,4,5,9):
        for spare,op,index in product((0,1),range(5),(*range(n+2),MAX)):
            yield n,spare,op,index,-1
    for spare,op,index,deny in product((0,1),range(5),(0,2,4,5),range(8)):
        yield 4,spare,op,index,deny


def illegal(tmp):
    def check(name,args,locals_,lines,reason):
        path=tmp/f'{name}.vive'
        library=os.path.relpath(CORE/'std/owned_vector.vive',tmp.resolve())
        path.write_text(f'import {library}\nproc bad in {args} ok = err =\n  locals index:word {locals_}\n  set index 0\n  '+
                        '\n  '.join(lines)+'\nend\n')
        p=subprocess.run([BINS/'vive','check',path],capture_output=True,text=True)
        assert p.returncode==1 and reason in p.stderr,(name,p.stderr)
    for op in ('insert','remove'):
        args='vec:buffer<owner> item:owner' if op=='insert' else 'vec:buffer<owner> item?:owner'
        check('borrow_'+op,args,'r:ref<owner>',
              ['buffer.borrow r vec 0 else fail',f'call vector_{"insert_reserved" if op=="insert" else "remove"}<owner> vec index item else fail','drop r','fault','fail:','fault'],
              'live read span or reference')
    check('held','vec:buffer<owner> item:owner','r:ref<owner>',
          ['ref.local r item','call vector_insert_reserved<owner> vec index item else fail','drop r','fault','fail:','fault'],'live read span or reference')
    check('occupied','vec:buffer<owner> item:owner','x:word',
          ['call vector_remove<owner> vec index item else fail','fault','fail:','fault'],'must be vacant')
    check('type','vec:buffer<owner> item:word','x:word',
          ['call vector_insert_reserved<owner> vec index item else fail','fault','fail:','fault'],'expected owner')


def main(sanitize):
    histories=list(cases())
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'shift','vive_shift']))
        exe=tmp/'trace'
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        cc=os.environ.get('CC','cc')
        subprocess.run([cc,'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',exe],check=True)
        inputs=''.join(' '.join(map(str,args))+'\n' for args in histories)
        rows=subprocess.check_output([exe],input=inputs,text=True).splitlines()
        assert len(rows)==len(histories)
        reference=0
        for i,(args,row) in enumerate(zip(histories,rows)):
            ok,h,calls,events=expected(*args)
            fields=row.split()
            assert list(map(int,fields[:3]))==[ok,h,calls] and [tuple(map(int,e.split(','))) for e in fields[3:]]==events, (args,row,(ok,h,calls,events))
            if i%29==0 or (args[0:2]==(4,0) and args[3]==2):
                denied=['--deny-allocation',str(args[-1])] if args[-1]>=0 else []
                ref=json.loads(subprocess.check_output([BINS/'nativeC','reference',SOURCE,'shift',*map(str,args[:4]),*denied]))
                assert ref=={'status':'ok' if ok else 'err','result':h if ok else None},(args,ref)
                reference+=1
        alias=tmp/'alias.c'
        alias.write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'index_alias','vive_alias']))
        with alias.open('a') as f:
            f.write('\n#include <assert.h>\nint main(void) { uint64_t h; for(uint64_t i=0;i<3;++i) { assert(vive_alias(i,&h) && h==i*257+51); } assert(!vive_alias(3,&h) && !vive_alias(UINT64_MAX,&h)); }\n')
        subprocess.run([cc,'-O2',*flags,'-I',CORE/'runtime',alias,'-o',tmp/'alias'],check=True)
        subprocess.run([tmp/'alias'],check=True)
        illegal(tmp)
    print(f'{len(histories)} original-pointer traces, {reference} reference runs, 5 scalar alias cases and 5 invalid type/loan cases passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
