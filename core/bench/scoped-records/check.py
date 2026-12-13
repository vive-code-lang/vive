"""Exercise exact-view moves, independent item lifetimes, allocation refusal and fault disposal."""
import argparse
from collections import deque
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
NATIVE = CORE / '.lake/build/bin/nativeC'
MASK = 2**64 - 1


def expected(n, mask):
    h = 7
    queue = deque(range(1, n + 1))
    for i in range(n):
        x = queue.pop() if (mask >> (i % 64)) & 1 else queue.popleft()
        h = ((h * 33 + x) * 33 + len(queue)) & MASK
    return (h * 33 + 1) & MASK if n else h


def rejected(tmp):
    imports = ('import std.owned_vector (Vector)\n'
               'import std.vector_iter (VectorIter, vector_iter, vector_iter_next)\n')
    root = 'a:ref<Vector<word>> b:ref<Vector<word>>'
    sig = f'pub proc bad in {root} ok = err =\n'
    opened = '  locals x:VectorIter<word>@a y:VectorIter<word>@b item:ref<word>\n  call vector_iter<word> a x else fail\n'
    cases = {
        'different construction view': (sig + '  locals x:VectorIter<word>@b\n  call vector_iter<word> a x else fail\n  drop x', 'different view'),
        'different advancing view': (sig + opened + '  call vector_iter_next<word> b x item else fail\n  fault', 'different view'),
        'different move view': (sig + opened + '  move x y\n  drop y', 'different view'),
        'moved position': (sig + opened.replace('y:VectorIter<word>@b', 'y:VectorIter<word>@a') +
                           '  move x y\n  drop x\n  drop y', 'not definitely live'),
        'escaping local view': ('pub proc bad in a:Vector<word> out?:VectorIter<word>@local ok = out err =\n'
                                '  locals local:ref<Vector<word>>\n  fault', 'incoming view on both exits'),
        'forgotten anchor': ('pub proc bad in a:ref<Vector<word>> x:VectorIter<word> ok = err =\n  fault', 'must name its shared view'),
        'wrong view type': ('pub proc bad in a:ref<word> x:VectorIter<word>@a ok = err =\n  fault', 'needs ref<buffer<word>>'),
        'storing a position': ('record Box field:VectorIter<word>\n' + sig + '  fault', 'cannot be stored'),
        'storing in a vector': (sig + '  locals xs:Vector<VectorIter<word>>\n  fault', 'cannot be stored'),
        'generic erasure': ('proc discard<T> in x:T ok - err -\n  drop x\n  return ok\nend\n' +
                            sig + opened + '  call discard<VectorIter<word>> x else fail', 'cannot be stored'),
        'drop root with range': ('pub proc bad in v:Vector<word> ok v err v\n  locals a:ref<Vector<word>> x:VectorIter<word>@a\n'
                                 '  ref.local a v\n  call vector_iter<word> a x else fail\n  drop a\n  drop x', 'live read span or reference'),
        'item outlives range': ('pub proc bad in v:Vector<word> ok v err v\n  locals a:ref<Vector<word>> x:VectorIter<word>@a item:ref<word>\n'
                                '  ref.local a v\n  call vector_iter<word> a x else fail\n'
                                '  call vector_iter_next<word> a x item else empty\n  drop x\n  drop a\n  drop item\n  fault\nempty:\n  fault',
                                'live read span or reference'),
        'private path': (sig + opened + '  unpack x i j\n  fault', 'private to its module'),
        'sibling projections': ('record Twins left:Vector<word> right:Vector<word>\n'
                                'pub proc bad in both:ref<Twins> ok = err =\n  locals a:ref<Vector<word>> b:ref<Vector<word>> x:VectorIter<word>@a item:ref<word>\n'
                                '  ref.field a both left\n  ref.field b both right\n  call vector_iter<word> a x else fail\n'
                                '  call vector_iter_next<word> b x item else fail\n  fault', 'different view'),
    }
    for label, (source, message) in cases.items():
        path = tmp / 'bad.vive'
        path.write_text(imports + source + '\nfail:\n  fault\nend\n')
        result = subprocess.run([NATIVE, 'export', path, 'bad', 'vive_bad'], capture_output=True, text=True)
        assert result.returncode and message in result.stderr, (label, result.stderr)
    return len(cases)


def check(sanitize):
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        (tmp / 'unit.c').write_bytes(subprocess.check_output([NATIVE, 'export', HERE / 'walk.vive', 'walk', 'vive_walk']))
        flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'] if sanitize else []
        exe = tmp / 'walk'
        subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-O2', *flags, '-I', tmp, '-I', CORE / 'runtime', HERE / 'host.c', '-o', exe], check=True)
        cases = list(itertools.product((0,1,2,3,7,16,63,64,67), (0,1,2,5,10,255,0xa5a5a5a5a5a5a5a5,MASK), (0,1), (-1,0,1,2)))
        lines = subprocess.check_output([exe], input=''.join('%d %d %d %d\n' % case for case in cases), text=True).splitlines()
        refs = 0
        for j, ((n,mask,fault,deny), line) in enumerate(zip(cases, lines, strict=True)):
            ok, digest, calls, *released = line.split()
            total = 1 + bool(n)
            refused = 0 <= deny < total
            trapped = not refused and bool(fault)
            good = not refused and not trapped
            assert int(ok) == good and int(digest) == (expected(n,mask) if good else 0), (n,mask,fault,deny,line)
            assert int(calls) == (deny+1 if refused else total)
            assert released == ([] if refused else [f'{int(bool(n))},8,{n}'])
            if j % 41 == 0 or (n in (0,3,67) and mask == 5):
                args = [NATIVE, 'reference', HERE / 'walk.vive', 'walk', str(n), str(mask), str(fault)]
                if deny >= 0:
                    args += ['--deny-allocation', str(deny)]
                ref = subprocess.run(args, capture_output=True, text=True)
                if trapped:
                    assert ref.returncode and 'fault in procedure' in ref.stderr
                else:
                    assert ref.returncode == 0 and json.loads(ref.stdout) == dict(status='ok' if good else 'err',result=int(digest) if good else None)
                refs += 1
        invalid = rejected(tmp)
        print(f'{len(cases)} two-iterator histories, single scratch release or refusal; {refs} Reference cases; {invalid} rejected scope escapes')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize', action='store_true')
    check(p.parse_args().sanitize)
