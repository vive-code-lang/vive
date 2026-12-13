"""Check slice iterator advancement, borrowed elements, interval origins and refusal."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
BIN=CORE/'.lake/build/bin'
MASK=2**64-1

sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import observed_export
from core.tests.integration.reference_cases import Call, check_calls, native_rows, owner_trace


def negative(tmp):
    lib='std.slice_iter (SliceIter, slice_iter, slice_iter_next)\nimport std.owned_vector (Vector)'
    base='pub proc bad(data:slice<word>, other:slice<word>) ok = err =\n  locals it:SliceIter<word>@data item:ref<word>\n  call slice_iter<word> data it else fail\n'
    local='pub proc bad(vec:Vector<word>, n:word) ok = err =\n  locals data:slice<word> it:SliceIter<word>@data item:ref<word>\n  slice.open data vec 0 n else no_view\n  call slice_iter<word> data it else no_iter\n'
    exits='\nno_view:\n  fault\nno_iter:\n  fault'
    cases=[
        (base+'  call slice_iter_next<word> other it item -> fail fail','different view'),
        (local+'  drop data\n  drop it\n  fault'+exits,'live read span or reference'),
        (local+'  call slice_iter_next<word> data it item else fail\n  drop it\n  drop data\n  drop item\n  fault'+exits,'live read span or reference'),
        ('pub proc bad(data:slice<word>, low:word, high:word, it?:SliceIter<word>@data) ok data it err data low high\n  pack it low high\n  return ok','private'),
    ]
    for text,expected in cases:
        p=tmp/'bad.vive';p.write_text('import '+lib+'\n'+text+'\nfail:\n  fault\nend\n')
        result=sp.run([BIN/'vive','check',p],text=True,capture_output=True)
        assert result.returncode==1 and expected in result.stderr,(expected,result.stderr)
    return len(cases)

def check(tmp,sanitize,resolver):
    bad=negative(tmp)
    stock=tmp/'stock'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2021','-O',HERE/'stock.rs','-o',stock],check=True)
    original, observed = observed_export(CORE, HERE / 'probe.vive', 'iter_trace', 'vive_iter',
                                         'read_borrow', 'observe_returned', resolver=resolver)
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if sanitize else []
    for label,code in [('normal',original),('observed',observed)]:
        (tmp/'unit.c').write_text(code)
        sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,HERE/'audit.c','-o',tmp/label],check=True)
    focus={(8,1,6,7,1),(8,0,8,MASK,3),(8,2,5,1,2)}
    cases=sorted(focus|{(n,f,k,j,mode) for n in (0,1,3,8,17) for f,k,j,mode in product(
        {0,1,n//2,n,MASK},{0,1,n//2,n,n+1,MASK},{0,1,2,n//2,n,n+1,MASK},range(4))})
    outcomes=dict(zip(cases,native_rows(stock,cases),strict=True))
    trials=[(*case,-1) for case in cases]
    for case in sorted(focus):
        trials.extend((*case,d) for d in range(10))
    results=native_rows(tmp/'observed',trials);pristine=native_rows(tmp/'normal',trials)
    refs = []
    for i,case in enumerate(trials):
        n,f,k,skip,mode,deny=case
        normal,views=pristine[2*i:2*i+2]
        value,physical=results[2*i:2*i+2]
        assert normal==value and physical.split('|')[0]==views.split('|')[0],case
        ok, h, attempts, ids = owner_trace(value)
        failed=0<=deny<=n and n>0
        if failed:
            assert ok == 0 and h == 0 and attempts == deny + 1 and physical=='|',case
        else:
            expected,windows,tags=outcomes[case[:-1]].split('|')
            assert ok == 1 and h == int(expected) and physical==windows+'|'+tags,(case,value,physical,outcomes[case[:-1]])
        created=max(0,deny-1) if failed else n
        assert sorted(ids)==[(j+1,16,j) for j in range(created)],(case,ids)
        refs.append(Call('iter_trace', case[:-1], None if failed else h, fuel=3_000_000, deny=deny))
    check_calls(HERE / 'probe.vive', refs, CORE)
    views,reads=map(int,native_rows(tmp/'observed',trials,'--summary')[0].split())
    print(len(cases),'stock;',len(trials),'pristine and observed native;',len(refs),'Reference;',bad,'type refusals;',views,'original views;',reads,'resident element borrows')
    held=tmp/'held'
    (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',HERE/'held.vive','held_trace','vive_shift']))
    sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime','-I',tmp,
            HERE.parent/'vector-shifts/audit.c','-o',held],check=True)
    cases=list(product((0,1,MASK),(0,2,MASK),(0,1,2,MASK),(0,1)))
    stock_held=dict(zip(cases,native_rows(stock,cases,'--held'),strict=True))
    trials=[(*case,d) for case in cases for d in (-1,0,1,2,3)]
    refs = []
    for case, line in zip(trials, native_rows(held, trials), strict=True):
        a,b,skip,back,deny=case;selected=(a,b) if not back else (b,a)
        h=(7*33+(selected[skip] if skip<2 else 17))&MASK
        ok=deny<0 or deny>=3
        actual = owner_trace(line)
        events = [(2,16,b),(1,16,a)] if ok else [(1,16,a)] if deny == 2 else []
        assert int(stock_held[case[:-1]]) == h
        assert actual == (ok, h if ok else 0, 3 if ok else deny + 1, events), (case, actual)
        refs.append(Call('held_trace', case[:-1], h if ok else None, fuel=3_000_000, deny=deny))
    check_calls(HERE / 'held.vive', refs, CORE)
    print(len(cases),'mandatory stock;',len(trials),'mandatory custody histories;',len(refs),'mandatory Reference')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--resolver',type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        check(Path(d).resolve(), args.sanitize, args.resolver)
