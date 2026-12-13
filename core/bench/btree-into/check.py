"""Check original owned entries, fused mixed-end iteration and zero additional allocations."""
from collections import Counter, deque
from functools import cache
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = (1 << 64) - 1


@cache
def keys(n, prune):
    ranks = {3*i if i+1 < n else MASK for i in range(n) if not prune or i % 3 != 1}
    if prune:
        ranks.update(3*i+1 for i in range(1, n, 6))
    return sorted(ranks)


@cache
def oracle(kind, n, prune, pattern, limit, retry):
    remaining = deque(keys(n, prune))
    seen = []
    h = 7
    while True:
        h = (h*33 + len(remaining)) & MASK
        if not remaining:
            break
        if len(seen) == limit:
            h = (h*33 + 17) & MASK
            if not retry:
                break
        key = remaining.pop() if pattern >> (len(seen) % 64) & 1 else remaining.popleft()
        seen.append(key)
        for value in ((key, key, key ^ 90) if kind == 'map' else (key,)):
            h = (h*33 + value) & MASK
    return h, seen


def outputs(exe, cases, *args):
    return sp.check_output([exe, *args], input=''.join(' '.join(map(str, c))+'\n' for c in cases),
                           text=True).splitlines()


def compile_fixture(tmp, native, cc, sanitize, source, entry, name, *flags):
    (tmp/'unit.c').write_bytes(sp.check_output([native, 'export', source, entry, 'vive_into']))
    sanitizers = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if sanitize else []
    exe = tmp/name
    sp.run([cc, '-O2', '-std=c11', *sanitizers, *flags, '-I', tmp, '-I', CORE/'runtime',
            HERE/'host.c', '-o', exe], check=True)
    return exe


def compile_host(tmp, native, cc, kind, sanitize, trace, baseline=False):
    source = HERE.parent/'btree-bounds/bounds.vive' if baseline else HERE/'into.vive'
    entry = ('build_only' if kind == 'map' else 'set_build_only') if baseline else kind+'_into_history'
    name = kind+('-build' if baseline else '-into')+('-trace' if trace else '')
    flags = (['-DTRACE'] if trace else []) + (['-DBASE'] if baseline else [])
    return compile_fixture(tmp, native, cc, sanitize, source, entry, name, *flags)


def trace(tmp, native, cc, kind, sanitize):
    base = compile_host(tmp, native, cc, kind, sanitize, True, True)
    into = compile_host(tmp, native, cc, kind, sanitize, True)
    count = 0
    for n, order, prune in itertools.product((0, 1, 9, 23, 35), range(2), range(2)):
        init = (n, order, prune, 0, n, 0)
        calls = int(outputs(base, [(*init, -1)])[0].split()[2])
        denies = [-1, *range(calls+2)]
        baselines = outputs(base, [(*init, d) for d in denies])
        resident = set(keys(n, prune))
        for pattern, limit, retry in [(0, n+1, 0), (MASK, n+1, 0), (0xaaa5, n+1, 0),
                                       (0xa5, n//2, 0), (0xa5, n//2, 1)]:
            args = (n, order, prune, pattern, limit, retry)
            actual = outputs(into, [(*args, d) for d in denies])
            expected, visited = oracle(kind, n, prune, pattern, limit, retry)
            for d, b, result in zip(denies, baselines, actual, strict=True):
                ok, _, attempts, *events = b.split()
                status, h, used, *release = result.split()
                assert (status, used) == (ok, attempts), (kind, args, d, b, result)
                assert int(h) == (expected if int(status) else 0)
                assert Counter(release) == Counter(events)
                if ok == '0' or kind == 'set':
                    assert release == events
                else:
                    parts = {int(e.split(',')[2]): e for e in events}
                    assert len(parts) == len(events)
                    prefix = [e for e in events if int(e.split(',')[2]) not in resident]
                    remaining = resident.difference(visited)
                    suffix = [parts[k] for k in sorted(remaining)]
                    assert release == prefix+[parts[k] for k in visited]+suffix, (kind, args, d, b, result)
                count += 1
    return count


def projection_custody(tmp, vive):
    for module, prefix, cursor, marker in (
        ('btree', 'btree', 'BTreeIntoProjection', 'BTree'),
        ('owned_hash_map', 'map', 'HashMapIntoProjection', 'MapOnly'),
    ):
        for side in ('keys', 'values'):
            for selected in ('Parcel', 'word'):
                other = 'word' if selected == 'Parcel' else 'Parcel'
                types = f'{selected},{other}' if side == 'keys' else f'{other},{selected}'
                file = tmp/'project.vive'
                file.write_text(f'import std.{module} ({cursor}, {marker}{side.title()}, {prefix}_into_{side}_next)\n'
                                'resource Parcel data:owner\n'
                                f'proc step in it:{cursor}<{types},{marker}{side.title()}> item?:{selected} ok = item err =\n'
                                f'  call {prefix}_into_{side}_next<{types}> it item ?\n  return ok\nend\n')
                result = sp.run([vive, 'check', file], capture_output=True, text=True)
                if selected == 'Parcel':
                    assert result.returncode == 0, result.stderr
                else:
                    assert result.returncode and 'implicit disposer' in result.stderr, result.stderr


def check_resources(tmp, native, cc, sanitize):
    source = HERE/'pending.vive'
    exe = compile_fixture(tmp, native, cc, sanitize, source, 'pending', 'pending', '-DTRACE', '-DPENDING')
    total = 0
    for n, reverse in itertools.product((0, 1, 9, 23, 35), range(2)):
        c = (n, reverse, 0, 0, 0, 0)
        expected_keys = list(range(1, n+1))
        if reverse:
            expected_keys.reverse()
        h = 7
        for k in expected_keys:
            h = ((h*33+k)*33 + k+100) & MASK
        r = sp.check_output([native, 'reference', source, 'pending', str(n), str(reverse), '--fuel', '8000000'])
        assert json.loads(r) == dict(status='ok', result=h)
        complete = outputs(exe, [(*c, -1)])[0].split()
        allocations = int(complete[2])
        denies = [-1, *range(allocations+1)]
        for d, row in zip(denies, outputs(exe, [(*c, d) for d in denies]), strict=True):
            ok, digest, count, *events = row.split()
            restored = [int(e.split(',')[2]) for e in events]
            assert len(set(restored)) == len(restored) and all(101 <= w <= n+100 for w in restored)
            if d < 0 or d == allocations:
                assert (int(ok), int(digest), int(count), restored) == (1, h, allocations, [k+100 for k in expected_keys])
            else:
                assert ok == '0' and digest == '0' and int(count) == d+1
            total += 1
    imported = 'import std.btree (BTreeIntoIter, btree_into_drop)\n'
    for typ, operation, expected in [
        ('word', 'drop iter', 'has no implicit disposer'),
        ('Parcel', 'call btree_into_drop<word,Parcel> iter ?', 'has no implicit disposer'),
        ('word', 'fault', 'has no implicit disposer'),
        ('word', 'unpack iter', 'private to its module'),
    ]:
        bad = tmp/'abandon.vive'
        bad.write_text(imported + 'resource Parcel contents:owner\n'
                       + f'proc abandon in iter:BTreeIntoIter<word,{typ}> ok - err -\n  {operation}\n  return ok\nend\n')
        rejected = sp.run([native.parent/'vive', 'check', bad], capture_output=True, text=True)
        assert rejected.returncode == 1 and expected in rejected.stderr, (typ, operation, rejected.stderr)
    projection_custody(tmp, native.parent/'vive')
    return total


def tagged_histories(tmp, native, cc, sanitized, rust, kind):
    src = HERE/'tagged.vive'
    entry = 'tagged_'+kind
    plain = compile_fixture(tmp, native, cc, sanitized, src, entry, entry, '-DTAGGED')
    traced = compile_fixture(tmp, native, cc, sanitized, src, entry, entry+'-trace', '-DTAGGED', '-DTRACE')
    cases = [(n, cap, mask, limit)
             for n in (0,1,4,5,7,9,11,23,49,51,255,257)
             for cap in sorted({5, max(4,n), max(5,n+8)})
             for mask in (0,MASK,0xaaaaaaaaaaaaaaaa,0xa5)
             for limit in sorted({0,1,n//2,n,n+1})]
    host = lambda c: (c[0],c[1],0,c[2],c[3],0,-1)
    actual = outputs(plain, list(map(host,cases)))
    stock = outputs(rust, cases, kind)
    small = [c for c in cases if c[0] <= 23]
    allocation_rows = dict(zip(small,outputs(traced,list(map(host,small))),strict=True))
    counts = {}
    refs = 0
    for i, (case, result, row) in enumerate(zip(cases,actual,stock,strict=True)):
        n, cap, mask, limit = case
        keys = deque(range(n))
        taken = [keys.pop() if mask >> (i % 64) & 1 else keys.popleft() for i in range(min(n,limit))]
        h = 7
        for rank in taken:
            h = (h*33+rank)&MASK
        ids = [2*k+d for k in [*taken,*keys] for d in (range(2) if kind=='map' else range(1))]
        assert list(map(int,row.split())) == [h,*ids] and result == f'1 {h}', (kind,case,result,row)
        if case in allocation_rows:
            ok,digest,attempts,*events=allocation_rows[case].split()
            tokens = [tuple(map(int,event.split(','))) for event in events]
            assert ok=='1' and int(digest)==h
            assert [t[2] for t in tokens]==ids and len({t[0] for t in tokens})==len(tokens), (kind,case,tokens,ids)
            assert all(t[1]==8 for t in tokens)
            assert counts.setdefault((n,cap),attempts)==attempts
        if i%71==0 and n<=51:
            value = sp.check_output([native,'reference',src,entry,*map(str,case),'--fuel','16000000'])
            assert json.loads(value)==dict(status='ok',result=h)
            refs+=1
    print(f'{kind}: {len(cases)} tagged Rust Drop and reserve histories; {len(small)} allocation-order traces; '
          f'{refs} Reference',flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin-dir', type=Path, default=CORE/'.lake/build/bin')
    ap.add_argument('--sanitize', action='store_true')
    opts = ap.parse_args()
    native = opts.bin_dir/'nativeC'
    cc = os.getenv('CC', 'cc')
    with tempfile.TemporaryDirectory() as dest:
        tmp = Path(dest)
        rust = tmp/'rust'
        sp.run([os.getenv('RUSTC','rustc'), '--edition=2021', '-O', HERE/'oracle.rs', '-o', rust], check=True)
        drop_rust = tmp/'drop-rust'
        sp.run([os.getenv('RUSTC','rustc'), '--edition=2021', '-O', HERE/'drop_order.rs', '-o', drop_rust], check=True)
        cases = [(n, order, prune, mask, limit, retry)
                 for n, order, prune, mask, retry in itertools.product(
                     (0, 1, 2, 4, 8, 9, 10, 23, 49, 50, 125, 256, 1025), range(2), range(2),
                     (0, MASK, 0xaaaaaaaaaaaaaaaa, 0x5555555555555555, 0xfedcba9876543210, 1 << 63), range(2))
                 for limit in sorted({0, 1, n//2, max(0,n-1), n, n+1})]
        for kind in ('map','set'):
            exe = compile_host(tmp,native,cc,kind,opts.sanitize,False)
            actual = outputs(exe, [(*c,-1) for c in cases])
            stock = outputs(rust, cases, kind)
            refs = 0
            for i, (c, v, rs) in enumerate(zip(cases,actual,stock,strict=True)):
                n, _, prune, mask, limit, retry = c
                want, _ = oracle(kind,n,prune,mask,limit,retry)
                assert v == f'1 {want}' and rs == str(want), (kind,c,v,rs,want)
                if i%109 == 0 and n <= 256:
                    r=sp.check_output([native,'reference',HERE/'into.vive',kind+'_into_history',*map(str,c),
                                       '--fuel','20000000'])
                    assert json.loads(r) == dict(status='ok',result=want), (kind,c,r)
                    refs+=1
            calls=trace(tmp,native,cc,kind,opts.sanitize)
            print(f'{kind}: {len(cases)} Rust, sorted-owner and native histories; {refs} Reference; '
                  f'{calls} allocation/transfer/drop histories',flush=True)
            tagged_histories(tmp,native,cc,opts.sanitize,drop_rust,kind)
        total = check_resources(tmp,native,cc,opts.sanitize)
        print(f'{total} mandatory-resource denial/settlement histories, 10 Reference and 4 rejected disposal/visibility programs')



if __name__=='__main__':
    main()
