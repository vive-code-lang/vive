"""Compare complete external byte images, including arbitrary record padding and suffixes."""
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import random
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
forever = 2**64 - 1

def run(argv, inp=None):
    p = subprocess.run(argv, input=inp, text=True, capture_output=True)
    if p.returncode: raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-1000:], p.stderr[-2200:]))
    return p.stdout

def key(record):
    field = 4 if len(record) >= 8 else 0
    return int.from_bytes(record[field:field+min(4,len(record))], "little")

def table(n, width, shape):
    rng = random.Random(n * 101 + width * 13 + shape)
    ranks = [(0x80000000 if k % 3 else 0) + k//2 for k in range(n)]
    if shape == 0: ranks.sort()
    if shape == 1: ranks.sort(reverse=True)
    if shape == 2: rng.shuffle(ranks)
    if shape == 3: ranks = [0xffffffff] * n
    rows = []
    for rank in ranks:
        row = bytearray(rng.randbytes(width))
        field, size = (4 if width >= 8 else 0), min(4,width)
        row[field:field+size] = (rank % (1 << (8*size))).to_bytes(size, "little")
        rows.append(bytes(row))
    return b"\xa7\x0f\x8c" + b"".join(rows) + b"\x93\xe8\x73\xfb"

def open_extent(data, base, count, width):
    return base <= len(data) and width != 0 and count <= (len(data)-base)//width

# Exercise recovery on the same pending comparison, including its exact windows.
retry_source = out/'retry.vive'
retry = (here/'borrowed.vive').read_text().replace('import ../../std/record_span.vive',
    'import storage\nimport '+os.path.relpath(here.parents[1]/'std/record_span.vive',out))
retry = retry.replace('relation:word calls:word\n','relation:word calls:word again_a:word again_b:word again_size:word\n')
retry = retry.replace('  call compare_bytes data[a,size]', '''  call record_sort_answer data compare 3 order -> bad_order retry_windows
retry_windows:
  call record_compare_windows data compare again_a again_b again_size else bad_compare
  eq a again_a else bad_compare
  eq b again_b else bad_compare
  eq size again_size else bad_compare
  drop again_a
  drop again_b
  drop again_size
  call compare_bytes data[a,size]''')
retry_source.write_text(retry)
sources = [('record_case', here/'swap.vive'), ('record_sort', here/'borrowed.vive'), ('record_sort_retry',retry_source)]
checks = {}
for symbol, src in sources:
    checks[symbol] = run([bins/'vive','check',src]).strip()
    args = [bins/'nativeC','export',src,(symbol if symbol=='record_case' else 'borrowed_sort'),
            'vive_'+symbol]
    if symbol != 'record_case': args += ['--trust-foreign-module',src]
    (out/(symbol+'.c')).write_text(run(args))
(out/'noalloc.h').write_text('#include <stdlib.h>\n#define VV_MALLOC(n) (abort(),(void*)0)\n#define VV_CALLOC(n,s) (abort(),(void*)0)\n#define VV_REALLOC(p,n) (abort(),(void*)0)\n')
for variant, flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
    for suffix,symbol in [('', 'record_sort'),('-retry', 'record_sort_retry')]:
        run([os.environ['CC'],*flags,'-std=c11','-include',out/'noalloc.h','-I',issuer/'runtime',
             '-DSORT_FN=vive_'+symbol,out/'record_case.c',out/(symbol+'.c'),here/'native.c','-o',out/(variant+suffix)])

swaps, sorts = [], []
for n,width in product((0,1,2,5), (1,4,8,9,16)):
    data = table(n,width,2)
    for i,j in product(sorted({0,1,max(0,n-1),n,forever}),repeat=2):
        for field in sorted({0, max(0,width-4), width-1, forever}):
            swaps.append(((0,3,n,width,i,j,field,forever,0), data))
for n,width,shape in product((*range(19),31,64,256), (1,4,8,9,16), range(4)):
    data = table(n,width,shape)
    for stop, policy in [(forever,0),(0,1),(3,1),(n//2,2)]:
        sorts.append(((1,3,n,width,0,0,0,stop,policy),data))
for op in (0,1):
    for base,n,width in [(0,0,1),(0,1,1),(1,0,1),(forever,0,8),(0,0,0),(0,forever,16),(3,2,forever)]:
        for data in (b'',bytes(range(17))):
            (sorts if op else swaps).append(((op,base,n,width,0,0,0,forever,0),data))

cases = swaps + sorts
tape = ''.join(' '.join(map(str,[*args,len(data),data.hex()]))+'\n' for args,data in cases)
(out/'native-input.tsv').write_text(tape)
actual = run([out/'release'],tape)
for variant in ('fatal','release-retry','fatal-retry'):
    assert run([out/variant],tape) == actual,variant
(out/'native-output.tsv').write_text(actual)
ref = []
stats = Counter()
for index,((args,initial),line) in enumerate(zip(cases,actual.splitlines(),strict=True)):
    op,base,n,width,i,j,field,stop,policy = args
    st,value,calls,hexdata = line.split(' ')
    ok, value, calls = int(st), int(value), int(calls)
    final = bytes.fromhex(hexdata)
    valid = open_extent(initial,base,n,width)
    if op == 0:
        data = bytearray(initial)
        swapped = valid and i<n and j<n
        if swapped:
            a,b=base+i*width,base+j*width
            data[a:a+width],data[b:b+width] = data[b:b+width],data[a:a+width]
        want = swapped and width>=4 and field<=width-4
        expected = int.from_bytes(data[base+i*width+field:base+i*width+field+4],'little') if want else forever
        assert ok==want and value==expected and final==data and calls==0,(index,args,line)
        stats['swap_ok' if ok else 'swap_refused'] += 1
        if index%23==0 or (base!=3 and index%3==0):
            enc = lambda image: ','.join(map(str,image)) or '-'
            ref.append(' '.join(map(str,[enc(initial),base,n,width,i,j,field,ok,value,enc(data)])))
    elif not valid:
        assert (ok,value,calls,final)==(0,forever,0,initial),(args,line)
        stats['sort_invalid'] += 1
    else:
        end = base+n*width
        before = [initial[k:k+width] for k in range(base,end,width)]
        after = [final[k:k+width] for k in range(base,end,width)]
        assert final[:base]==initial[:base] and final[end:]==initial[end:] and Counter(before)==Counter(after),(args,line)
        if ok:
            assert value==calls and calls<=stop and [key(x) for x in after]==sorted(map(key,before)),(args,line)
            if n<=16: assert after==sorted(before,key=key),(args,line)
            stats['sort_complete'] += 1
        else:
            assert value==forever and calls==stop+1,(args,line)
            stats['provider_refusal' if policy==1 else 'invalid_relation'] += 1
(out/'reference.tsv').write_text('\n'.join(ref)+'\n')
reference = run(['lean','--run',here/'Reference.lean',here/'swap.vive',out/'reference.tsv']).strip()
report = dict(source=run(['git','-C',here,'rev-parse','HEAD']).strip(), issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(), checked=checks, counts=stats, invalid_answer_retry=len(sorts), reference=reference)
(out/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
print(stats, reference)
