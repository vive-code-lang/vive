"""Compare ordered split_off with Rust and replay every allocator refusal with original owners."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess as sp

from recover_check import BIN, CORE, HERE, MASK, SOURCE, native


def model(kind, case, refused=False):
    n, q, _, reverse = case
    h = 23 if refused else 7
    tags = []

    def fold(word):
        nonlocal h
        h = (h * 33 + word) & MASK

    def settle(rank, base):
        tag = (rank + base) & MASK
        fold(rank)
        fold(tag)
        tags.append(tag)

    settle(q, 3_000_000)
    ranks = range(1, 2*n, 2)
    groups = ([ranks] if refused else [[r for r in ranks if r < q], [r for r in ranks if r >= q]])
    if reverse and not refused:
        groups.reverse()
    for index, group in enumerate(groups):
        if index:
            fold(0xfeed)
        for rank in group:
            settle(rank, 1_000_000)
            if kind == 'map':
                settle(rank, 2_000_000)
    return h, tags


def static_refusals(out):
    tree = 'BTreeSet<Scheduled>'
    prefix = f'import {os.path.relpath(SOURCE, out)}\n'
    cases = [
        ('borrowed-input', f'proc wrong in tree:{tree} q:ref<Scheduled> high?:{tree} ok = high err =\n'
         f'  locals view:ref<{tree}>\n  ref.local view tree\n'
         '  call btree_set_split_off<Scheduled> tree q high -> split refused\nsplit:\n  drop view\n  return ok\n'
         'refused:\n  drop view\n  return err\nend\n', 'has a live read span or reference'),
        ('unsettled-upper', f'proc wrong in tree:{tree} q:ref<Scheduled> ok = err =\n  locals high:{tree}\n'
         '  call btree_set_split_off<Scheduled> tree q high -> split refused\nsplit:\n  drop high\n  return ok\n'
         'refused:\n  return err\nend\n', 'no implicit disposer'),
    ]
    for name, body, reason in cases:
        source = out/(name+'.vive')
        source.write_text(prefix+body)
        result = sp.run([BIN/'vive', 'check', source], capture_output=True, text=True)
        (out/(name+'.stderr')).write_text(result.stderr)
        assert result.returncode == 1 and reason in result.stderr, (name, result.stderr)


def trace_row(line):
    ok, digest, calls, *events = line.split()
    return int(ok), int(digest), int(calls), [tuple(map(int, s.split(','))) for s in events]


def run(kind, out, rust):
    out.mkdir()
    entry = 'split_off_'+kind
    (out/'unit.c').write_bytes(sp.check_output([BIN/'nativeC', 'export', SOURCE, entry, 'vive_entry_probe']))
    cc = os.getenv('CC', 'cc')
    for name, flags in [('native', []), ('trace', ['-DTRACE', '-DVIVE_OWNER_TRACE_CAPACITY=1024'])]:
        sp.run([cc, '-O2', '-std=c11', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                '-I', CORE/'runtime', '-I', out, *flags, HERE/'recover_host.c', '-o', out/name], check=True)

    cases = [(n, q, shape, reverse) for n in (0,1,2,4,5,9,10,17,65,127,257,1024)
             for q,shape,reverse in product(sorted({0,1,2,n,n+1,max(0,2*n-2),max(0,2*n-1),2*n,MASK}), range(3), range(2))]
    text = ''.join(' '.join(map(str, v))+'\n' for v in cases)
    (out/'cases.tsv').write_text(text)
    rows = native(out/'native', [(*v, -1) for v in cases])
    stock = sp.check_output([rust, 'split-'+kind], input=text, text=True).splitlines()
    (out/'native.tsv').write_text('\n'.join(rows)+'\n')
    (out/'rust.tsv').write_text('\n'.join(stock)+'\n')
    for case, row, other in zip(cases, rows, stock, strict=True):
        h, _ = model(kind, case)
        assert row == f'1 {h}' and int(other) == h, (kind, case, row, other, h)

    refs = []
    def reference(case, deny, status, result):
        flags = [] if deny < 0 else ['--deny-allocation', str(deny)]
        actual = json.loads(sp.check_output([BIN/'nativeC', 'reference', SOURCE, entry, *map(str,case),
                                             '--fuel', '8000000', *flags]))
        refs.append(dict(case=case, deny=deny, output=actual))
        assert actual == dict(status=status, result=result), (kind, case, deny, actual, result)
    for case in cases[::23]:
        if case[0] <= 65:
            reference(case, -1, 'ok', model(kind, case)[0])

    normal = setup_refused = split_refused = 0
    with (out/'custody.tsv').open('w') as journal:
        for n in (0,1,4,9,17):
            for q, shape, rev in product(sorted({0,1,n,max(0,2*n-1),2*n,MASK}), (0,2), (0,1)):
                case = n,q,shape,rev
                baseline = native(out/'trace', [(*case,-1)])[0]
                ok, digest, calls, events = trace_row(baseline)
                want, tags = model(kind, case)
                assert (ok,digest) == (1,want) and [e[2] for e in events] == tags, (case, baseline)
                ids = {tag: attempt for attempt, size, tag in events}
                pivot_id = ids[tags[0]]
                assert len(ids) == len(events) and len(set(ids.values())) == len(ids)
                assert all(size == 8 for _,size,_ in events) and max(ids.values()) == pivot_id
                # Rank walks existing nodes without scratch. Only a nonempty
                # destination obtains its three backing allocations.
                reserves = 3 if 1 < q <= 2*n-1 else 0
                assert calls-pivot_id-1 == reserves, (case,pivot_id,calls)
                denied_rows = native(out/'trace', [(*case,d) for d in range(calls+1)])
                for deny, row in enumerate(denied_rows):
                    print(*case, deny, row, sep='\t', file=journal)
                    ok, digest, _, actual = trace_row(row)
                    if deny == calls:
                        assert row == baseline
                        normal += 1
                    elif deny <= pivot_id:
                        assert (ok,digest) == (0,0), (kind,case,deny,row)
                        assert sorted(actual) == sorted(e for e in events if e[0] < deny), (kind,case,deny,actual)
                        setup_refused += 1
                    else:
                        before, original = model(kind, case, refused=True)
                        assert (ok,digest) == (1,before), (kind,case,deny,row,before)
                        assert actual == [(ids[t],8,t) for t in original], (kind,case,deny,actual,original)
                        split_refused += 1
                    if shape == 2 and rev == 1 and q == n and deny in (0,pivot_id,pivot_id+1,calls-1):
                        reference(case, deny, 'ok' if ok else 'err', digest if ok else None)
    # Exercise both orientations of the linear path on multi-level trees.
    # The destination reserves three arrays; denying any of them must leave
    # every old allocation reachable through the original input.
    large = []
    for n in (129,257):
        boundary = max(64, 3*(n//8))
        counts = {n//2, n//2+1}
        for side in (boundary-1,boundary,boundary+1):
            counts.update((side,n-side))
        large.extend((n,2*count,shape,back) for count,shape,back
                     in product(sorted(counts),(0,2),(0,1)))
    large_originals = large_denials = 0
    with (out/'large-custody.tsv').open('w') as journal:
        original = native(out/'trace', [(*case,-1) for case in large])
        stock_large = sp.check_output([rust,'split-'+kind], input=''.join(
            ' '.join(map(str,c))+'\n' for c in large), text=True).splitlines()
        for case, line, stock_digest in zip(large,original,stock_large,strict=True):
            ok, digest, calls, events = trace_row(line)
            expected, tags = model(kind,case)
            assert ok and digest == int(stock_digest) == expected
            assert [e[2] for e in events] == tags
            ids = {tag: attempt for attempt,size,tag in events}
            assert len(set(ids.values())) == len(events) and all(e[1]==8 for e in events)
            assert calls == ids[tags[0]] + 4
            large_originals += len(events)
            print(*case, -1, line, sep='\t', file=journal)
            for denied, fault in zip(range(calls-3,calls), native(out/'trace',
                    [(*case,d) for d in range(calls-3,calls)]), strict=True):
                ok, got, _, actual = trace_row(fault)
                before, order = model(kind,case,refused=True)
                assert (ok, got) == (1, before) and actual == [(ids[k],8,k) for k in order]
                print(*case, denied, fault, sep='\t', file=journal)
                large_denials += 1
    (out/'reference.json').write_text(json.dumps(refs, indent=2)+'\n')
    return dict(normal=len(cases), references=len(refs), traced_controls=normal,
                setup_refusals=setup_refused, original_tree_after_refusal=split_refused,
                large_controls=len(large), large_originals=large_originals, large_denials=large_denials)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    out = parser.parse_args().out.resolve()
    out.mkdir(parents=True)
    compiler = [os.environ['RUSTC']] if 'RUSTC' in os.environ else ['rustc','+1.88.0']
    version = sp.check_output([*compiler,'--version'], text=True)
    assert version.startswith('rustc 1.88.0 '), version
    (out/'rust-version.txt').write_text(version)
    sp.run([*compiler, '--edition=2021', '-O', HERE/'stock.rs', '-o', out/'rust'], check=True)
    summary = {k:run(k, out/k, out/'rust') for k in ('map','set')}
    (out/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    static_refusals(out)
    print(summary)


if __name__ == '__main__':
    main()
