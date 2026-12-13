"""Check lazy set algebra, original allocation identities, early close and exhaustion."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE/'.lake/build/bin'
SOURCE = HERE/'trace.vive'
MASK = 2**64 - 1


def oracle(a, b, op, limit, denied):
    calls = 0
    release = []
    def alloc():
        nonlocal calls
        i = calls
        calls += 1
        return None if i == denied else i

    def drop(items):
        release.extend(x for x in reversed(items) if x is not None)

    def build(mask, backwards):
        if alloc() is None or alloc() is None:
            return None
        cells = []
        ranks = [i for i in (reversed(range(4)) if backwards else range(4)) if mask & (1 << i)]
        for rank in [8, *ranks]:
            token = alloc()
            if token is None:
                drop(cells)
                return None
            cells.append((token,16,rank))
        query = alloc()
        if query is None:
            drop(cells)
            return None
        release.extend((cells[0], (query,16,8)))
        cells[0] = None
        if mask & 16:
            t = alloc()
            if t is None:
                drop(cells)
                return None
            cells[0] = (t,16,4)
        return cells

    left = build(a,False)
    if left is None:
        return 0,0,calls,release
    right = build(b,True)
    if right is None:
        drop(left)
        return 0,0,calls,release
    x = [e[2] for e in left if e]
    y = [e[2] for e in right if e]
    lx,ry = set(x),set(y)
    def scan(h,keys):
        for k in keys:
            h = (h*33 + k + 1) & MASK
        return (h*33 + len(keys)) & MASK
    if op <= 4:
        flows = [x + [k for k in y if k not in lx], [k for k in x if k in ry],
                 [k for k in x if k not in ry], [k for k in x if k not in ry] + [k for k in y if k not in lx], x]
        h = scan(0,flows[op][:limit])
    else:
        h = int((lx <= ry, ry <= lx, lx.isdisjoint(ry))[op-5])
    h = scan(scan(h,x),y)
    drop(left)
    drop(right)
    return 1,h,calls,release


def cases():
    for a,b in product(range(32),repeat=2):
        for op in range(5):
            for limit in (0,1,3,9):
                yield a,b,op,limit,-1
        for op in (5,6,7):
            yield a,b,op,9,-1
    for op,denied in product(range(8),range(18)):
        yield 29,11,op,9,denied


def illegal(tmp):
    imports = 'import std.owned_hash_set (HashSet, HashSetCursor, HashSetVisit, set_cursor, set_len, set_visit_close)\n'
    def reject(name,args,locals_,code,expected):
        f=tmp/(name+'.vive')
        f.write_text(imports+'pub proc bad('+args+') ok = err =\n  locals '+locals_+'\n  '+'\n  '.join(code)+'\nend\n')
        result=subprocess.run([BINS/'vive','check',f],text=True,capture_output=True)
        assert result.returncode == 1 and expected in result.stderr,(name,result.stderr)
    reject('held','visit:HashSetVisit<owner>','view:ref<HashSetVisit<owner>> cur:HashSetCursor<owner>',
           ['ref.local view visit','call set_visit_close<owner> visit cur else bad','drop view','fault','bad:','fault'],'live read span or reference')
    reject('moved','set:HashSet<word>','cur:HashSetCursor<word> n:word',
           ['call set_cursor<word> set cur else bad','call set_len<word> set n else bad','fault','bad:','fault'],'not definitely live')
    reject('private','visit:HashSetVisit<word>','r:ref<HashSetVisit<word>> field:ref<word>',
           ['ref.local r visit','ref.field field r slot','fault'],'private')


def main(sanitize):
    inputs = list(cases())
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'set_trace','vive_set_trace']))
        cc=os.getenv('CC','cc')
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe=tmp/'audit'
        subprocess.run([cc,'-O2',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',exe],check=True)
        text=''.join(' '.join(map(str,args))+'\n' for args in inputs)
        rows=subprocess.check_output([exe],input=text,text=True).splitlines()
        refs=0
        for i,(args,row) in enumerate(zip(inputs,rows,strict=True)):
            ok,h,calls,events=oracle(*args)
            fields=row.split()
            assert list(map(int,fields[:3]))==[ok,h,calls],(args,row,(ok,h,calls))
            actual=[tuple(map(int,e.split(','))) for e in fields[3:]]
            assert actual==events,(args,actual,events)
            if i%503==0 or (args[-1]>=0 and args[2]==3):
                denial=['--deny-allocation',str(args[-1])] if args[-1]>=0 else []
                ref=json.loads(subprocess.check_output([BINS/'nativeC','reference',SOURCE,'set_trace',*map(str,args[:4]),*denial]))
                assert ref=={'status':'ok' if ok else 'err','result':h if ok else None},(args,ref)
                refs+=1
        (tmp/'unit.c').write_bytes(subprocess.check_output(
            [BINS/'nativeC','export',SOURCE,'abandon_equal','vive_abandon_equal']))
        (tmp/'abandon.c').write_text(
            '#include "owner_trace.h"\n#include "unit.c"\n'
            'int main(void) { for (unsigned i=0;i<2;++i) { trace_begin(-1); uint64_t h=0; '
            'bool ok=vive_abandon_equal(i,&h); trace_print(ok,h); } }\n')
        subprocess.run([cc,'-O2',*flags,'-I',CORE/'runtime','-I',HERE.parent/'owned-vector',
                        tmp/'abandon.c','-o',exe],check=True)
        abandoned = subprocess.check_output([exe],text=True).splitlines()
        _,_,calls,ids = oracle(2,2,0,1,-1)
        # Destruction visits the other set before the separately held representative.
        expected = ids[:-2] + [ids[-1],ids[-2]]
        for row in abandoned:
            fields=row.split()
            assert list(map(int,fields[:3]))==[1,2,calls]
            assert [tuple(map(int,e.split(','))) for e in fields[3:]]==expected
        illegal(tmp)
    print(f'{len(inputs)} allocation-identity and set-algebra histories, {refs} reference cases, 2 equal-owner representative probes and 3 illegal loan/privacy cases passed')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
