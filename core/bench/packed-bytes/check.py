"""Check byte ordering, prefix lookup, physical packed storage and allocation refusal."""
import argparse
from itertools import product
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls

SOURCE=HERE/'probe.vive'
MASK=2**64-1


def fold(h, *values):
    for v in values:
        h = (h * 33 + v) & MASK
    return h


def corpus():
    rng=random.Random(7821)
    values={b'',b'a',b'a\0',b'a\0\0',b'a\xff',b'\xff\0',b'\xff\xff'}
    for n in (1,2,3,6,7,8,9,14,15,16,17,23,24,25,32,65):
        values.update((bytes(n), b'\xff'*n, bytes(range(n)), rng.randbytes(n)))
    return sorted(values)


def pair(data, a, an, b, bn, deny=-1):
    allocations=[]
    items=[]
    for pos,n in ((a,an),(b,bn)):
        if pos+n > len(data):
            break
        if n:
            allocations.append(8*((n+7)//8))
            if len(allocations)-1 == deny:
                break
        items.append(data[pos:pos+n])
    ok=len(items)==2
    h=0
    if ok:
        l,r=items
        h=fold(int(l>=r)+int(l>r), int(l.startswith(r)),int(r.startswith(l)),
               len(l),*l,len(r),*r)
    return (0,data,b'',a,an,b,bn,deny,int(ok),h,*(allocations+[0,0])[:2])


def pairs(keys):
    for i,(left,right) in enumerate(product(keys,repeat=2)):
        pad=b'\xa5'*(i%9)
        data=pad+left+b'\x9c'+right
        yield pair(data,len(pad),len(left),len(pad)+len(left)+1,len(right))
    data=bytes(range(33))
    for a,an,b,bn in ((0,8,8,17),(1,8,5,20),(7,0,33,0),(33,0,0,9),
                      (34,0,0,1),(2,MASK,0,0),(0,1,32,2),(MASK,1,0,0)):
        for deny in (-1,0,1):
            yield pair(data,a,an,b,bn,deny)


def prefixes(keys):
    rng=random.Random(451)
    for count in (0,1,9,27,len(keys)):
        entries=rng.sample(keys,count)
        entries+=entries[::3]
        rng.shuffle(entries)
        data=b''.join(bytes([len(k)])+k for k in entries)
        bindings={}
        for i,k in enumerate(entries):
            bindings.setdefault(k,i)
        prefixes={b'', b'a', b'\xff', b'\xff\xff',bytes(8), b'\xff'*8,b'\xff'*9}
        prefixes.update(k[:length] for k in entries for length in (1,7,8,9,17))
        for prefix,limit in product(sorted(prefixes),(0,1,5,99)):
            matched=[k for k in sorted(bindings) if k.startswith(prefix)][:limit]
            h=1
            for k in matched:
                h=fold(h,len(k),*k,bindings[k])
            yield (1,data,prefix,limit,0,0,0,-1,1,fold(h,len(matched)),0,0)
    yield (1,b'\x08abc',b'',1,0,0,0,-1,0,0,0,0)


def row(case):
    k,data,pre,*numbers=case
    return ' '.join(map(str,[k,data.hex() or '-',pre.hex() or '-',*numbers]))+'\n'


def reference(case):
    k,data,pre,a,an,b,bn,deny,ok,h,*_ = case
    args = ('hex:' + data.hex(),)
    if k:
        return Call('prefix_map', (*args, 'hex:' + pre.hex(), a), h if ok else None, deny=deny, fuel=1_500_000)
    return Call('packed_case', (*args, a, an, b, bn), h if ok else None, deny=deny, fuel=1_500_000)


def main(sanitize):
    keys=corpus()
    comparisons=list(pairs(keys))
    scans=list(prefixes(keys))
    cases=comparisons+scans
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        for name,symbol,dest in [('packed_case','vive_packed_case','pair.c'),('prefix_map','vive_prefix_map','map.c')]:
            (tmp/dest).write_bytes(subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',SOURCE,name,symbol]))
        data=''.join(row(x) for x in cases)
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        for portable in ([],['-U__BYTE_ORDER__']):
            exe=tmp/'check'
            subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2',*flags,*portable,'-I',CORE/'runtime','-I',tmp,
                            HERE/'driver.c',tmp/'map.c','-o',exe],check=True)
            assert int(subprocess.check_output([exe],input=data,text=True)) == len(cases)
        selected=comparisons[::181]+comparisons[-24:]+scans[::103]+scans[-1:]
        check_calls(SOURCE, [reference(c) for c in selected], CORE)
    print(f'{len(comparisons)} byte-pair and {len(scans)} B-tree prefix cases match; exact allocation sizes and refusal, native and portable byte order, {len(selected)} Lean reference cases')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
