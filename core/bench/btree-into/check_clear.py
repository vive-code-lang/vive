"""Clear and refill ordered maps and sets, including empty-only recovery."""
import argparse
from collections import deque
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from check import CORE, HERE, MASK, compile_fixture, keys, outputs

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.reference_cases import Call, check_calls


def expect(case):
    n, _, prune, pattern, refill, rounds = case
    pending = deque(keys(n, prune))
    h = 7
    released = []
    for r in range(rounds + 1):
        h = (33 * h + len(pending)) & MASK
        order = 1 if r == rounds else pattern
        if order not in (0, 3):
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


def check_obligations(tmp, native, cc, sanitize):
    source = HERE/'pending.vive'
    program = compile_fixture(tmp, native, cc, sanitize, source, 'pending_reuse', 'held',
                              '-DPENDING', '-DTRACE')
    count = 0
    for key, value in product((0,1,65,MASK), (0,157,MASK)):
        case = (key,value,0,0,0,0)
        baseline = outputs(program,[(*case,-1)])[0].split()
        expected = ((7*33+key)*33+value) & MASK
        assert baseline[:2] == ['1',str(expected)], baseline
        attempts = int(baseline[2])
        controls = outputs(program,[(*case,i) for i in range(attempts+1)])
        for i,line in enumerate(controls):
            status,h,_,*events=line.split()
            ids=[tuple(map(int,e.split(','))) for e in events]
            assert all(attempt != i and size == 8 and tag==value for attempt,size,tag in ids)
            if i < attempts:
                assert status=='0' and h=='0' and not ids
            else:
                assert line.split()==baseline and len(ids)==1
            count += 1

    imported = ('import std.btree (BTreeMap, BTreeIntoIter, btree_clear, btree_clear_reuse, btree_into_reuse_empty)\n'
                'import std.btree_set (BTreeSet, btree_set_clear, btree_set_clear_reuse)\n')
    negatives = [
        ('map-drop', '''resource Parcel contents:owner
proc wrong in map:BTreeMap<word,Parcel> ok map err map
  call btree_clear<word,Parcel> map ?
  return ok
end''', 'has no implicit disposer'),
        ('set-drop', '''resource Key order rank:word contents:owner
proc wrong in set:BTreeSet<Key> ok set err set
  call btree_set_clear<Key> set ?
  return ok
end''', 'has no implicit disposer'),
        ('live-iterator', '''proc wrong in iter:BTreeIntoIter<word,word> tree?:BTreeMap<word,word> ok tree err iter
  locals view:ref<BTreeIntoIter<word,word>>
  ref.local view iter
  call btree_into_reuse_empty<word,word> iter tree -> ok bad
ok:
  drop view
  return ok
bad:
  drop view
  return err
end''', 'has a live read span or reference'),
        ('borrowed-set', '''proc wrong in set:BTreeSet<word> ok set err set
  locals view:ref<BTreeSet<word>>
  ref.local view set
  call btree_set_clear<word> set -> ok bad
ok:
  drop view
  return ok
bad:
  drop view
  return err
end''', 'has a live read span or reference'),
    ]
    negatives += [(name+'-reuse', body.replace('clear<', 'clear_reuse<'), reason)
                  for name, body, reason in negatives[:2]]
    for label,body,why in negatives:
        path=tmp/(label+'.vive');path.write_text(imported+body+'\n')
        result=sp.run([native.parent/'vive','check',path],capture_output=True,text=True)
        assert result.returncode==1 and why in result.stderr,(label,result.stderr)
    print(f'{count} retained-parcel denial/settlement histories, {len(negatives)} rejected ownership violations')


def check_growth(tmp, native, cc, sanitize):
    prog=compile_fixture(tmp,native,cc,sanitize,HERE/'clear.vive','refused_growth','growth','-DTRACE','-DPENDING')
    histories=rescues=0
    for n,direction in product((0,4,9,17,65,129,257),(0,1)):
        case=(n,direction,0,0,0,0)
        def digest(h):
            keys=deque(range(1,n+1))
            for i in range(n):
                k=keys.pop() if i % 2 else keys.popleft()
                h=(h*33*33 + k*33 + 3*k) & MASK
            return h
        base=outputs(prog,[(*case,-1)])[0].split()
        assert base[:2]==['1',str(digest(5))] and len(base)==3
        attempts=int(base[2])
        for i,line in enumerate(outputs(prog,[(*case,i) for i in range(attempts+1)])):
            ok,h,_=line.split()
            if i in (3,4,5):
                assert (ok,h)==('1',str(digest(4))),(case,i,line)
                rescues+=1
            elif i==attempts:
                assert line.split()==base
            else:
                assert (ok,h)==('0','0'),(case,i,line)
            histories+=1
    print(f'{histories} allocation-denial histories, {rescues} recovered initial growth refusals')


def check_first_after_clear(tmp, native, cc, sanitize, stock):
    source = HERE/'unreserved.vive'
    exe = compile_fixture(tmp, native, cc, sanitize, source, 'first_after_clear', 'first', '-DTRACE', '-DPENDING')
    cases = [(key, mode, 0, 0, 0, 0) for key, mode in product((0, 1, 31, MASK), range(4))]
    rust = outputs(stock, cases, 'first')
    refs = []
    histories = 0
    for case, expected in zip(cases, rust, strict=True):
        want = int(expected)
        rows = outputs(exe, [(*case, denied) for denied in range(-1, 7)])
        for denied, row in zip(range(-1, 7), rows, strict=True):
            ok, digest, attempts = map(int, row.split())
            if 0 <= denied < 3:
                assert (ok, digest, attempts) == (0, 0, denied + 1)
            else:
                retried = 3 <= denied < 6
                assert (ok, digest, attempts) == (1, (want + retried) & MASK, 6 + retried)
            histories += 1
        refs.append(Call('first_after_clear', case[:2], want, fuel=1_000_000))
    check_calls(source, refs, CORE)
    print(f'{histories} first insertion/entry histories, {len(cases)} stock empty-range controls and Reference')


def check(tmp, sanitize):
    native = CORE/'.lake/build/bin/nativeC'
    cc = os.getenv('CC', 'cc')
    source = HERE/'clear.vive'
    plain = compile_fixture(tmp, native, cc, sanitize, source, 'clear_history', 'clear')
    traced = compile_fixture(tmp, native, cc, sanitize, source, 'clear_history', 'trace', '-DTRACE')
    stock = tmp/'stock'
    sp.run([os.getenv('RUSTC', 'rustc'), '--edition=2024', '-O', HERE/'clear.rs', '-o', stock], check=True)
    cases = [(n, order, prune, pattern, refill, rounds)
             for n, order, prune, pattern in product((0,1,4,9,17,65,257), (0,1), (0,1), (0,1,2,3,0xaaaaaaaaaaaaaaab))
             for refill in sorted({0, 1, n//2, n+3, 2*n+1}) for rounds in (1,2)]
    got = outputs(plain, [(*c,-1) for c in cases])
    rust = outputs(stock,cases)
    refs = []
    for i,(case,line,comparison) in enumerate(zip(cases,got,rust,strict=True)):
        want,_ = expect(case)
        assert line == f'1 {want}' and comparison == str(want), (case,line,comparison,want)
        if i % 137 == 0 and case[0] <= 65:
            refs.append(Call('clear_history', case, want, fuel=16_000_000))
    check_calls(source, refs, CORE)

    small = [c for c in cases if c[0] <= 17 and c[4] <= 8 and c[5] == 2]
    traces = outputs(traced,[(*c,-1) for c in small])
    stock_events = outputs(stock,small,'events')
    alloc = {}
    for c,line,rust_row in zip(small,traces,stock_events,strict=True):
        n,order,prune,pattern,refill,rounds = c
        status,h,count,*events = line.split()
        want,settled = expect(c)
        # Fixture construction settles pruned originals before the first clear.
        removed = [MASK if i+1==n else 3*i for i in range(1,n,3)] if prune else []
        observed = [int(e.split(',')[2]) for e in events]
        assert (status,int(h),observed) == ('1',want,removed+settled),(c,line,removed,settled)
        assert list(map(int,rust_row.split())) == [want,*observed],(c,rust_row,observed)
        key = n,order,prune,refill,rounds,pattern==0
        assert int(count)==alloc.setdefault(key,int(count))
    print(f'{len(cases)} Rust/finite-set clear and refill histories, {len(refs)} Reference, {len(small)} allocation and disposal traces')
    check_growth(tmp,native,cc,sanitize)
    check_first_after_clear(tmp,native,cc,sanitize,stock)
    check_obligations(tmp,native,cc,sanitize)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    with tempfile.TemporaryDirectory() as out:check(Path(out),p.parse_args().sanitize)
