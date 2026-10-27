"""Clear and refill ordered maps and sets, including empty-only recovery."""
import argparse
from collections import deque
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

from check import CORE, HERE, MASK, compile_fixture, keys, outputs


def expect(case):
    n, _, prune, pattern, refill, rounds = case
    pending = deque(keys(n, prune))
    h = 7
    released = []
    for r in range(rounds + 1):
        h = (33 * h + len(pending)) & MASK
        order = 1 if r == rounds else pattern
        if order:
            i = 0
            while pending:
                k = pending.pop() if (order - 1) >> (i % 64) & 1 else pending.popleft()
                released.append(k)
                h = (33 * h + k) & MASK
                i += 1
        else:
            released.extend(pending)
        if r < rounds:
            pending = deque(r * 65537 + k for k in range(1, refill + 1))
    return h, released


def check(tmp, sanitize):
    native = CORE/'.lake/build/bin/nativeC'
    cc = os.getenv('CC', 'cc')
    source = HERE/'clear.vive'
    plain = compile_fixture(tmp, native, cc, sanitize, source, 'clear_history', 'clear')
    traced = compile_fixture(tmp, native, cc, sanitize, source, 'clear_history', 'trace', '-DTRACE')
    stock = tmp/'stock'
    sp.run([os.getenv('RUSTC', 'rustc'), '--edition=2024', '-O', HERE/'clear.rs', '-o', stock], check=True)
    cases = [(n, order, prune, pattern, refill, rounds)
             for n, order, prune, pattern in product((0,1,4,9,17,65,257), (0,1), (0,1), (0,1,2,0xaaaaaaaaaaaaaaab))
             for refill in sorted({0, 1, n//2, n+3, 2*n+1}) for rounds in (1,2)]
    got = outputs(plain, [(*c,-1) for c in cases])
    rust = outputs(stock,cases)
    refs = 0
    for i,(case,line,comparison) in enumerate(zip(cases,got,rust,strict=True)):
        want,_ = expect(case)
        assert line == f'1 {want}' and comparison == str(want), (case,line,comparison,want)
        if i % 137 == 0 and case[0] <= 65:
            value = json.loads(sp.check_output([native,'reference',source,'clear_history',*map(str,case),'--fuel','16000000']))
            assert value == dict(status='ok',result=want)
            refs += 1

    small = [c for c in cases if c[0] <= 17 and c[4] <= 8 and c[5] == 2]
    traces = outputs(traced,[(*c,-1) for c in small])
    alloc = {}
    for c,line in zip(small,traces,strict=True):
        n,order,prune,pattern,refill,rounds = c
        status,h,count,*events = line.split()
        want,settled = expect(c)
        # Fixture construction settles pruned originals before the first clear.
        removed = [MASK if i+1==n else 3*i for i in range(1,n,3)] if prune else []
        observed = [int(e.split(',')[2]) for e in events]
        assert (status,int(h),observed) == ('1',want,removed+settled),(c,line,removed,settled)
        key = n,order,prune,refill,rounds
        assert int(count)==alloc.setdefault(key,int(count))
    print(f'{len(cases)} Rust/finite-set clear and refill histories, {refs} Reference, {len(small)} allocation and disposal traces')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    with tempfile.TemporaryDirectory() as out:check(Path(out),p.parse_args().sanitize)
