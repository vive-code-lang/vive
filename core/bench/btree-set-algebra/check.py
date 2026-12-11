"""Compare lazy ordered-set algebra with stock Rust and tagged sorted residents."""
import argparse
import itertools
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SRC = HERE/'algebra.vive'
NATIVE = CORE/'.lake/build/bin/nativeC'
MAX = (1<<64)-1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls


def result_keys(case):
    n,m,x,y,s,t,op,flags,_ = case
    left = {(x+i*s)&MAX for i in range(n)}
    right = left if flags&4 else {(y+i*t)&MAX for i in range(m)}
    ranks = (left|right, left&right, left-right, left^right)[op]
    from_smaller_right = (op==1 and ranks and min(left)!=max(right) and max(left)!=min(right)
                          and len(right)<=len(left)//16)
    return [(rank, (3*rank+(1 if flags&4 or (rank in left and not from_smaller_right) else 2))&MAX)
            for rank in sorted(ranks)]


def expected(case):
    if case[6]==4:
        return 7
    keys = result_keys(case)
    limit = case[8]
    visible = keys[:limit]
    mark = 225 if len(visible)<limit else 224
    data = [word for pair in visible for word in pair] + [mark]
    if visible:
        data.extend(visible[0])
    h = 7
    for word in data:
        h = (33*h + word)&MAX
    return h


def outputs(exe, cases):
    inputs = ''.join(' '.join(map(str,case))+'\n' for case in cases)
    return sp.check_output([exe],input=inputs,text=True).splitlines()


def check(tmp, flags):
    (tmp/'unit.c').write_bytes(sp.check_output([NATIVE,'export',SRC,'algebra','vive_range']))
    def build(name, *extra):
        exe=tmp/name
        sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,*extra,'-I',tmp,'-I',CORE/'runtime',
                HERE.parent/'btree-bounds/range_host.c','-o',exe],check=True)
        return exe
    native=build('algebra')
    trace=build('trace','-DTRACE')
    rust=tmp/'stock'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O',HERE/'stock.rs','-o',rust],check=True)
    layouts=[(0,0,0,0,1,1),(0,11,2,1,1,2),(17,0,2,1,2,1),(1,1,7,7,1,1),
             (19,19,0,0,1,1),(21,19,0,1,2,2),(21,19,0,39,2,2),
             (23,19,0,44,2,1),(23,19,18,0,2,1),(37,11,1,2,2,3),
             (31,2,0,9,1,9),(32,2,0,9,1,9),(33,2,0,9,1,9),
             (2,31,9,0,9,1),(2,32,9,0,9,1),(2,33,9,0,9,1),
             (33,2,0,32,1,1),(33,2,2,1,1,1),(65,3,MAX-9,MAX-2,1,2),
             (3,65,MAX-2,MAX-9,2,1),(127,5,0,5,1,19)]
    cases=[(*layout,op,order,limit) for layout in layouts for op,order,limit in
           itertools.product(range(4),(0,1,2,3,4,7),(0,1,2,7,255))]
    actual=outputs(native,[(*case,-1) for case in cases])
    stock=outputs(rust,cases)
    calls = []
    for i,(case,observed,control) in enumerate(zip(cases,actual,stock,strict=True)):
        want=expected(case)
        assert observed==f'1 {want}' and int(control)==want,(case,observed,control,want,result_keys(case))
        if i%121==0:
            calls.append(Call('algebra', case, want))
    check_calls(SRC, calls, CORE)
    # Deny each traversal allocation, including a refusal opening the second
    # side. A single retry must release the first partial position and succeed.
    traces=0
    for n,m,x,y,s,t in [(0,0,0,0,1,1),(3,4,0,0,1,1),(1,17,2,0,1,1),(17,1,0,2,1,1),(9,5,0,17,2,2)]:
        base=(n,m,x,y,s,t)
        build_only=(*base,4,0,20)
        first=outputs(trace,[(*build_only,-1)])[0].split()
        builds=int(first[2])
        for op,limit in itertools.product(range(4),(0,20)):
            case=(*base,op,0,limit)
            want=expected(case)
            full=outputs(trace,[(*case,-1)])[0].split()
            assert full[:2]==['1',str(want)]
            attempts=int(full[2])
            assert builds<=attempts<=builds+2,(case,builds,attempts)
            orig_events=first[3:]
            assert full[3:]==orig_events,(case,orig_events,full)
            denied=range(attempts+1)
            base_rows=outputs(trace,[(*build_only,d) for d in denied])
            rows=outputs(trace,[(*case,d) for d in denied])
            retries=outputs(trace,[(*base,op,8,limit,d) for d in denied])
            for d,b,normal,retry in zip(denied,base_rows,rows,retries,strict=True):
                if d<builds:
                    assert normal==b and retry==b,(case,d,b,normal,retry)
                else:
                    hit= d<attempts
                    assert normal.split()[:2]==(['0','0'] if hit else ['1',str(want)])
                    assert retry.split()[:2]==['1',str(want)]
                    assert normal.split()[3:]==retry.split()[3:]==orig_events
                traces+=2
    return len(cases), len(calls), traces


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    options=p.parse_args()
    flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if options.sanitize else []
    with tempfile.TemporaryDirectory() as d:
        counts=check(Path(d),flags)
    print(f'{counts[0]} Rust/sorted/native tagged algebra histories, {counts[1]} Reference, {counts[2]} allocation and retry histories')
