"""Compare linked-list edits, cursor positions, both traversal orders, append and split."""
import argparse
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
GHOST=256


def histories():
    # Keep every prefix around the first pool growth, both ends, middle erases
    # and slot reuse. A live cursor stays on the same node when adjacent nodes change.
    edits=[(9,0,k) for k in range(12)] + [(6,0,0)]+[(0,0,0)]*5
    edits += [(3,0,35),(2,0,27),(5,127,0),(4,0,0),(1,0,0),(4,0,0)]
    edits += [(15,4,0),(12,0,59),(13,0,63),(14,0,0),(7,0,0),(0,0,0),(3,0,90),(2,0,91)]
    edits += [(15,255,0),(15,0,0),(14,0,0),(17,127,0),(16,0,59)]
    for i in range(len(edits)+1):
        yield edits[:i]
    for seed in range(12):
        rng=random.Random(seed)
        ops=[(rng.randrange(18),rng.randrange(36),rng.randrange(256)) for _ in range(1500)]
        for n in (1,12,41,135,410,1500):
            yield ops[:n]
    for op in (8,9):
        pops=[(op,0,k%256) for k in range(769)]
        pops += [(10+(i%2),0,0) for i in range(769)]
        pops += [(op,0,k%256) for k in range(600)]
        for n in (5,64,769,1150,1538,2138):
            yield pops[:n]


def expected(ops):
    primary,donor=[],[]
    cursor=None
    result=[]
    for op,arg,value in ops:
        status,old=1,GHOST
        if op < 2:
            if cursor is not None:
                p=cursor+(1 if op==0 else -1)
                cursor=p if 0<=p<len(primary) else None
            status=int(cursor is not None)
        elif op < 4:
            before=op==3
            if cursor is None:
                primary.insert(len(primary) if before else 0,value)
            else:
                primary.insert(cursor if before else cursor+1,value)
                cursor+=int(before)
        elif op == 4:
            if cursor is None:
                status=0
            else:
                old=primary.pop(cursor)
                if cursor==len(primary):cursor=None
        elif op == 5:
            if cursor is None:
                status=0
            else:
                old=primary[cursor];primary[cursor]^=arg
        else:
            if op==8:primary.insert(0,value)
            elif op==9:primary.append(value)
            elif op in (10,11):
                if primary:old=primary.pop(0 if op==10 else -1)
                else:status=0
            elif op==12:donor.insert(0,value)
            elif op==13:donor.append(value)
            elif op==14:
                primary.extend(donor);donor.clear()
            elif op==15:
                if arg>len(primary):status=0
                else:
                    donor.extend(primary[arg:]);del primary[arg:]
            elif op==16:old=int(value in primary)
            cursor=(len(primary)-1 if op==7 else 0) if primary else None
        result.extend((status,old,primary[cursor] if cursor is not None else GHOST))
    for reverse in (False,True):
        for items in (primary,donor):
            result.extend((len(items),*(reversed(items) if reverse else items)))
    return result


def main(sanitize):
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t);c=tmp/'unit.c';exe=tmp/'trace'
        c.write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',HERE/'history.vive','list_trace','vive_list_history']))
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        # Reuse the byte-input / byte-output framing from ordered shape traces.
        subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11',*flags,'-Dvive_shape=vive_list_history','-I',CORE/'runtime',
                        CORE/'bench/ordered/shape_driver.c',c,'-o',exe],check=True)
        total=count=0
        for ops in histories():
            data=bytes(x for op in ops for x in op)
            out=subprocess.check_output([exe,str(len(data))],input=data)
            observed=[x[0] for x in struct.iter_unpack('<H',out)]
            want=expected(ops)
            assert observed==want,(count,len(ops),next(((i,a,b) for i,(a,b) in enumerate(zip(observed,want)) if a!=b),None))
            count+=1;total+=len(ops)
    print(f'{count} linked-list histories, {total} edits, exact cursor/return observations and bidirectional snapshots match')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
