"""Compare resize_with producer calls, prefix custody and allocation refusals."""
import gzip
import json
import os
from pathlib import Path
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = (1 << 64) - 1


def model(case, deny, *, stock=False):
    n, cap, target, stop, extra = case
    items, drops = [], []
    attempts = calls = 0

    def allocate():
        nonlocal attempts
        attempt = attempts
        attempts += 1
        return None if attempt == deny else attempt

    def item(tag):
        index = allocate()
        return None if index is None else (index, 16, tag)

    def failed():
        return 0, 0, attempts, drops + items[::-1]

    if cap and allocate() is None:
        return failed()
    for i in range(n):
        owner = item(i)
        if owner is None:
            return failed()
        items.append(owner)
    phase = 1
    if target < n:
        drops.extend(items[target:])
        del items[target:]
    if target > cap:
        if target == MASK or allocate() is None:
            phase = 3
        else:
            cap = max(target, 2 * cap, 4 if stock or cap == 0 else 0)
    while phase == 1 and len(items) < target:
        calls += 1
        if calls == stop:
            phase = 2
        else:
            produced = item(n + calls - 1)
            if produced is None:
                phase = 2
            else:
                items.append(produced)
    if phase == 1 and extra:
        surplus = item(999)
        if surplus is not None:
            drops.append(surplus)
    h = 7
    for value in [phase, calls, len(items), cap, *(v[2] for v in reversed(items))]:
        h = (33 * h + value) & MASK
    return 1, h, attempts, drops + items[::-1]


def tape(rows):
    return ''.join(' '.join(map(str, r)) + '\n' for r in rows)


def run(out, issuer):
    out.mkdir()
    bins = issuer / '.lake/build/bin'
    source = HERE / 'trace.vive'
    stock = out / 'stock'
    sp.run([os.environ['RUSTC'], '--edition=2021', '-O', HERE / 'stock.rs', '-o', stock], check=True)
    (out / 'unit.c').write_bytes(sp.check_output([bins / 'nativeC', 'export', source, 'resize_trace', 'vive_resize']))
    for name, opts in [('native', []), ('observed', ['-DOBSERVE'])]:
        sp.run([os.environ['CC'], '-O2', '-std=c11', '-fsanitize=address,undefined', '-fno-sanitize-recover=all',
                *opts, '-I', CORE / 'runtime', '-I', out, HERE / 'host.c', '-o', out / name], check=True)
    cases = [(n, cap, target, stop, extra) for n in (0, 1, 4, 9, 17)
             for cap in sorted({n, n + 5}) for target in sorted({0, n // 2, n, n + 1, n + 6, MASK})
             for stop in (0, 1, 3) for extra in (0, 1)]
    (out / 'cases.tsv').write_text(tape(cases))
    rows = sp.check_output([stock], input=tape(cases), text=True)
    (out / 'rust.tsv').write_text(rows)
    for case, row in zip(cases, rows.splitlines(), strict=True):
        ok, h, _, drops = model(case, -1, stock=True)
        assert ok and list(map(int, row.split())) == [h, *(v[2] for v in drops)], (case, row, h, drops)
    rows = sp.check_output([out / 'native'], input=tape([(*c, -1) for c in cases]), text=True)
    (out / 'native.tsv').write_text(rows)
    for case, row in zip(cases, rows.splitlines(), strict=True):
        assert list(map(int, row.split())) == list(model(case, -1)[:2]), (case, row)
    trials = [(*case, deny) for case in cases for deny in [-1, *range(model(case, -1)[2] + 1)]]
    rows = sp.check_output([out / 'observed'], input=tape(trials), text=True)
    refs = []
    with gzip.open(out / 'histories.tsv.gz', 'wt') as original:
        for ix, (trial, row) in enumerate(zip(trials, rows.splitlines(), strict=True)):
            *case, deny = trial
            ok, h, attempts, drops = model(case, deny)
            values = row.split()
            assert list(map(int, values[:3])) == [ok, h, attempts], (trial, row, h, attempts)
            assert [tuple(map(int, v.split(','))) for v in values[3:]] == drops, (trial, row, drops)
            print(*trial, row, sep='\t', file=original)
            if case[2] != MASK and ix % 79 == 0:
                policy = ['--deny-allocation', str(deny)] if deny >= 0 else []
                answer = json.loads(sp.check_output([bins / 'nativeC', 'reference', source, 'resize_trace',
                                                     *map(str, case), *policy]))
                assert answer == dict(status='ok' if ok else 'err', result=h if ok else None), (trial, answer)
                refs.append(dict(case=trial, answer=answer))
    (out / 'reference.json').write_text(json.dumps(refs) + '\n')
    module = 'std.vector_resize (VectorResize, vector_resize_finish, vector_resize_with)\nimport std.owned_vector (Vector)'
    negative = {
        'held-vector': ('live read span or reference',
            'pub proc bad(v:Vector<word>, t:word) ok = err =\n'
            '  locals r:ref<word> e:VectorResize<word> left:word\n'
            '  buffer.borrow r v 0 else done\n  call vector_resize_with<word> v t e left -> settle denied\n'
            'settle:\n  drop r\n  call vector_resize_finish<word> e v -> done done\ndenied:\n  drop r\ndone:\n  return ok\nend'),
        'mandatory-suffix': ('no implicit disposer',
            'resource Duty value:owner\npub proc bad(v:Vector<Duty>, t:word) ok = err =\n'
            '  locals e:VectorResize<Duty> left:word\n  call vector_resize_with<Duty> v t e left else done\n'
            '  call vector_resize_finish<Duty> e v -> done done\ndone:\n  return ok\nend'),
        'private-quota': ('private to its module',
            'pub proc bad(e:ref<VectorResize<word>>, n?:word) ok = n err =\n'
            '  locals r:ref<word>\n  ref.field r e remaining\n  ref.word n r\n  drop r\n  return ok\nend')}
    for name, (reason, body) in negative.items():
        fixture = out / (name + '.vive')
        fixture.write_text('import ' + module + '\n' + body + '\n')
        result = sp.run([bins / 'vive', 'check', fixture], text=True, capture_output=True)
        (out / (name + '.stderr')).write_text(result.stderr)
        assert result.returncode == 1 and reason in result.stderr, (name, result.stderr)
    summary = dict(source=sp.check_output(['git', '-C', CORE, 'rev-parse', 'HEAD'], text=True).strip(),
                   issuer=sp.check_output(['git', '-C', issuer, 'rev-parse', 'HEAD'], text=True).strip(),
                   cases=len(cases), differing_growth_capacity=sum(model(c, -1)[1] != model(c, -1, stock=True)[1] for c in cases),
                   allocation_histories=len(trials), reference=len(refs), typed_refusals=list(negative))
    (out / 'qualification.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(summary)


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
