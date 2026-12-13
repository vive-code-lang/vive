"""Check returned references, original owning allocations, error exits and lifetime refusals."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE/'.lake/build/bin'
SOURCE = HERE/'project.vive'
MASK = 2**64 - 1


def cases():
    for n in (0,1,2,3,4,5,7,9,17):
        for index in (*range(n+2), MASK):
            for mode in range(2):
                for denied in (-1,*range(n+2)):
                    yield n,index,mode,denied


def expected(n,index,mode,denied):
    calls = 1+n if n else 0
    refused = 0 <= denied < calls
    fault = bool(n and mode and not refused)
    ok = not refused and not fault
    if refused:
        calls = denied+1
    count = max(0,denied-1) if refused else n
    h = (7*33 + n)*33 + n
    def fold(rank):
        nonlocal h
        h = ((h*33 + rank)*33 + (rank^90)) & MASK
    if index < n:
        fold(index)
        fold(index)
    else:
        h += 19
    if n:
        fold(n-1)
    return ok, h if ok else 0, calls, count, fault


def rejected(tmp):
    cases = {
        'local': ('proc bad in view:ref<owner> out?:ref<word>@view ok view out err view',
                  'locals x:word\n  set x 7\n  ref.local out x\n  return ok', 'must derive from'),
        'other': ('proc bad in a:ref<Vector<word>> b:ref<Vector<word>> out?:ref<word>@a ok a b out err a b',
                  'buffer.borrow out b 0 else empty\n  return ok\nempty:\n  return err', 'must derive from'),
        'forward_other': ('proc bad in a:ref<Vector<word>> b:ref<Vector<word>> i:word out?:ref<word>@a ok a b i out err a b i',
                          'call vector_get<word> b i out else miss\n  return ok\nmiss:\n  return err', 'must derive from'),
        'unknown': ('proc bad in a:ref<word> out?:ref<word>@other ok a out err a', 'fault', 'unknown borrow source'),
        'owned': ('proc bad in a:owner out?:ref<word>@a ok a out err a', 'fault', 'must be an incoming reference'),
        'incoming': ('proc bad in a:ref<word> out:ref<word>@a ok a out err a out', 'fault', 'vacant borrowed result'),
        'local_annotation': ('proc bad in a:ref<word> ok a err a', 'locals r:ref<word>@a\n  fault',
                             'a local borrow source requires a scoped record'),
        'drop_view': ('proc bad in vec:Vector<word> i:word ok = err =',
                      'locals view:ref<Vector<word>> item:ref<word> x:word\n  ref.local view vec\n'
                      '  call vector_get<word> view i item else no\n  drop view\n  ref.word x item\n  fault\nno:\n  fault',
                      'live read span or reference'),
        'heap_move': ('proc bad in heap:BinaryHeap<word> ok heap err heap',
                      'locals view:ref<BinaryHeap<word>> item:ref<word> x:word\n  ref.local view heap\n'
                      '  call heap_peek<word> view item else no\n  call heap_pop<word> heap x else no\n  ref.word x item\n  fault\nno:\n  fault',
                      'live read span or reference'),
        'missing_result': ('proc bad in a:ref<word> out?:ref<word>@a ok a out err a',
                           'return ok', 'not definitely live'),
        'error_result': ('proc bad in vec:Vector<word> i:word ok = err =',
                         'locals view:ref<Vector<word>> item:ref<word> x:word\n  ref.local view vec\n'
                         '  call lookup_inverted<word> view i item -> done held\nheld:\n  drop view\n  ref.word x item\n  fault\ndone:\n  fault',
                         'live read span or reference'),
    }
    for name,(header,body,reason) in cases.items():
        path=tmp/f'{name}.vive'
        # The inverted fixture is module-private, so give this client its own forwarding procedure.
        helpers = ('proc lookup_inverted<T> in v:ref<Vector<T>> i:word x?:ref<T>@v ok v i err v i x\n'
                   '  call vector_get<T> v i x -> held empty\nheld:\n  return err\nempty:\n  return ok\nend\n'
                   if name=='error_result' else '')
        imports = ('std.binary_heap (BinaryHeap, heap_peek, heap_pop)' if name == 'heap_move'
                   else 'std.owned_vector (Vector, vector_get)')
        path.write_text(f'import {imports}\n{helpers}{header}\n  {body}\nend\n')
        r=subprocess.run([BINS/'vive','check',path],capture_output=True,text=True)
        assert r.returncode==1 and reason in r.stderr,(name,reason,r.stderr)
    return len(cases)


def main(sanitize):
    runs=list(cases())
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'unit.c').write_bytes(subprocess.check_output([BINS/'nativeC','export',SOURCE,'projections','vive_projections']))
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe=tmp/'trace'
        subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime','-I',tmp,
                        HERE/'audit.c','-o',exe],check=True)
        inputs=''.join(f'{n} {i} {m} {d}\n' for n,i,m,d in runs)
        rows=subprocess.check_output([exe],input=inputs,text=True).splitlines()
        reference=faults=0
        for ix,((n,index,mode,denied),row) in enumerate(zip(runs,rows,strict=True)):
            ok,h,calls,count,fault=expected(n,index,mode,denied)
            state,digest,attempts,*owners=row.split()
            assert (int(state),int(digest),int(attempts))==(ok,h,calls),(n,index,mode,denied,row)
            released=[tuple(map(int,v.split(','))) for v in owners]
            all_owners=[(i+1,16,i) for i in range(count)]
            assert sorted(released)==all_owners,(n,index,mode,denied,released)
            if ok and n:
                assert released[0]==all_owners[-1]
            elif not fault:
                assert released==all_owners[::-1]
            if ix%79==0 or (n in (0,5) and index in (0,5,MASK) and denied==-1):
                args=[BINS/'nativeC','reference',SOURCE,'projections',str(n),str(index),str(mode)]
                if denied>=0:
                    args+=['--deny-allocation',str(denied)]
                proc=subprocess.run(args,text=True,capture_output=True)
                if fault:
                    assert proc.returncode==1 and 'fault in procedure' in proc.stderr,proc.stderr
                    faults+=1
                else:
                    assert proc.returncode==0 and json.loads(proc.stdout)=={
                        'status':'ok' if ok else 'err','result':h if ok else None},proc.stdout
                reference+=1
        negatives=rejected(tmp)
    print(f'{len(runs)} original-owner projection histories, {reference} reference cases '
          f'(including {faults} faults), and {negatives} lifetime/declaration refusals passed')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    main(parser.parse_args().sanitize)
