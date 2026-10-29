"""Compare refill contents and the real allocations paid by each half after split_off."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import sys

from recover_check import BIN, CORE, HERE, native

out = Path(sys.argv[1])
out.mkdir()
source = HERE/'split_refill.vive'
(out/'checked.stdout').write_bytes(sp.check_output([BIN/'vive','check',source]))
(out/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',source,'split_refill','vive_entry_probe']))
sp.run([os.environ['CC'],'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',
        '-DTRACE','-I',CORE/'runtime','-I',out,HERE/'recover_host.c','-o',out/'trace'],check=True)
sp.run([os.environ['RUSTC'],'--edition=2021','-O',HERE/'split_refill.rs','-o',out/'rust'],check=True)
cases = [(n,q,lo,hi) for n in (0,1,6,17) for q in sorted({0,1,n,2*n+1}) for lo,hi in product(range(2),repeat=2)]
tape = ''.join(' '.join(map(str,c))+'\n' for c in cases)
(out/'cases.tsv').write_text(tape)
stock = sp.check_output([out/'rust'],input=tape,text=True).splitlines()
rows = native(out/'trace',[(*c,-1) for c in cases])
(out/'rust.tsv').write_text('\n'.join(stock)+'\n')
(out/'native.tsv').write_text('\n'.join(rows)+'\n')
calls = {}
for c,expected,row in zip(cases,stock,rows,strict=True):
    ok,digest,attempts = map(int,row.split())
    assert ok == 1 and digest == int(expected), (c,expected,row)
    calls[c] = attempts
deltas = []
for n,q in dict.fromkeys(c[:2] for c in cases):
    base = calls[n,q,0,0]
    low = calls[n,q,1,0]-base
    high = calls[n,q,0,1]-base
    assert calls[n,q,1,1] == base+low+high, (n,q)
    if n == 0 or q > 2*n-1:
        assert (low,high) == (0,3), (n,q,low,high)
    elif q <= 1:
        assert (low,high) == (3,0), (n,q,low,high)
    deltas.append(dict(n=n,pivot=q,base=base,lower=low,upper=high))
denials = [(*c,d) for c in cases for d in range(calls[c]+1)]
failed = native(out/'trace',denials)
with (out/'denials.tsv').open('w') as journal:
    for c,row in zip(denials,failed,strict=True):
        print(*c,row,sep='\t',file=journal)
        ok,digest,_ = map(int,row.split())
        assert (ok,digest) == ((1,int(stock[cases.index(c[:4])])) if c[4] == calls[c[:4]] else (0,0)), (c,row)
refs = []
for c in cases[::5]:
    for d in (-1,calls[c]-1,calls[c]):
        flags = [] if d < 0 else ['--deny-allocation',str(d)]
        value = json.loads(sp.check_output([BIN/'nativeC','reference',source,'split_refill',*map(str,c),*flags]))
        ok = d < 0 or d == calls[c]
        assert value == dict(status='ok' if ok else 'err',result=int(stock[cases.index(c)]) if ok else None), (c,d,value)
        refs.append(dict(case=c,deny=d,result=value))
(out/'reference.json').write_text(json.dumps(refs)+'\n')
result = dict(cases=len(cases),denial_histories=len(denials),references=len(refs),deltas=deltas)
(out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
