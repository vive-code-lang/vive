"""Compare all split directions and original borrowed operands with safe stock Rust."""
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def tape(rows):
    return ''.join(' '.join(map(str, row)) + '\n' for row in rows)


def negative(bins, out):
    lib = os.path.relpath(CORE / 'std/slice_split_predicate.vive', out)
    fixtures = {
        'bounded-back': ('expected SliceSplit<word,SplitBothEnds>', '''proc bad in data:slice<word> it:SliceSplit<word,SplitAtMost>@data k:ref<word> ok = err =
  locals part:slice<word>
  call slice_split_next_back_equal<word> data it k part -> bad bad
bad:
  fault
end'''),
        'crossed-view': ('different view', '''proc bad in a:slice<word> b:slice<word> it:SliceSplit<word,SplitBothEnds>@a k:ref<word> ok = err =
  locals part:slice<word>
  call slice_split_next_equal<word,SplitBothEnds> b it k part -> bad bad
bad:
  fault
end'''),
        'held-subslice': ('live read span or reference', '''proc bad in vec:buffer<word> k:ref<word> n:word ok = err =
  locals data:slice<word> it:SliceSplit<word,SplitBothEnds>@data part:slice<word>
  slice.open data vec 0 n else failed
  call slice_split<word> data it else failed_open
  call slice_split_next_equal<word,SplitBothEnds> data it k part else exhausted
  drop it
  drop data
  fault
exhausted:
  fault
failed_open:
  fault
failed:
  fault
end''')}
    for name, (reason, body) in fixtures.items():
        path = out / (name + '.vive')
        path.write_text('import ' + lib + '\n' + body + '\n')
        p = sp.run([bins / 'vive', 'check', path], capture_output=True, text=True)
        (out / (name + '.stderr')).write_text(p.stderr)
        assert p.returncode == 1 and reason in p.stderr, (name, p.stderr)
    return list(fixtures)


def run(out, issuer):
    out.mkdir()
    bins = issuer / '.lake/build/bin'
    source = HERE / 'trace.vive'
    (out / 'checked.stdout').write_bytes(sp.check_output([bins / 'vive', 'check', source]))
    unit = sp.check_output([bins / 'nativeC', 'export', source, 'equal_trace', 'vive_equal'], text=True)
    signature = r'(static inline bool vv_p_\d+\(const (vv_ref_\d+) \*restrict a0, const \2 \*restrict a1, uint64_t \*restrict a2\) \{)'
    observed, count = re.subn(signature, r'\1\n  observe_equal(*a0, *a1);', unit)
    assert count == 1, [s for s in unit.splitlines() if 'const vv_ref_' in s and 'static inline' in s]
    # A local search window is borrowed internally. Only the finish output is a
    # yielded part, and both views must still point into the original source.
    observed, windows = re.subn(r'vv_slice_open\((&s\d+), \(\*a0\)\.data, \(\*a0\)\.len,',
                                r'original_window(\1, (*a0).data, (*a0).len,', observed)
    assert windows == 2, windows
    for name, text in [('pristine', unit), ('observed', observed)]:
        arm = out / name
        arm.mkdir()
        (arm / 'unit.c').write_text(text)
        flags = ['-DPRISTINE'] if name == 'pristine' else []
        sp.run([os.environ['CC'], '-O2', '-std=c11', '-fsanitize=address,undefined',
                '-fno-sanitize-recover=all', *flags, '-I', CORE / 'runtime', '-I', arm,
                HERE / 'host.c', '-o', arm / 'native'], check=True)
    sp.run([os.environ['RUSTC'], '--edition=2021', '-O', HERE / 'stock.rs', '-o', out / 'stock'], check=True)
    cases = set()
    for n in (0, 1, 5, 17):
        spans = {(0, n), (n, 0), (n//3, n-n//3), (min(n, 1), max(n-2, 0)), (n+1, 0), (0, 2**64-1)}
        for (first, amount), key, shape, kind, stop in product(spans, (0, 1, 7, 99), range(4), range(4), (0, 1, n+2)):
            choices = [(n+2, order) for order in range(4)] if kind < 2 else [(limit, 0) for limit in {0, 1, 3, n+2}]
            for limit, order in choices:
                cases.add((n, first, amount, key, shape, kind, limit, order, stop))
    cases = sorted(cases)
    stock_text = sp.check_output([out / 'stock'], input=tape(cases), text=True)
    (out / 'stock.tsv').write_text(stock_text)
    stock = dict(zip(cases, stock_text.splitlines(), strict=True))
    trials = [(*c, -1) for c in cases]
    trials.extend((n,0,n,0,3,0,n+2,2,n+2,deny) for n in (0,1,5,17) for deny in range(n+3))
    (out / 'cases.tsv').write_text(tape(trials))
    streams = []
    for arm in ('pristine', 'observed'):
        text = sp.check_output([out / arm / 'native'], input=tape(trials), text=True)
        (out / (arm + '.tsv')).write_text(text)
        streams.append(iter(text.splitlines()))
    probes = empty = nonempty = denials = 0
    refs = []
    for ix, (*case, deny) in enumerate(trials):
        n, first, amount, key, shape, kind, limit, order, stop = case
        header, blank = next(streams[0]), next(streams[0])
        other, observed = next(streams[1]), next(streams[1])
        assert header == other and blank == '|', (case, deny, header, other)
        status, digest, attempts, *events = header.split()
        failed = 0 <= deny <= n+1
        expected, reads, parts = stock[tuple(case)].split('|')
        expected_events = []
        if not failed:
            expected_events.append((n+1, 16, key))
        tags = [(i, i & 3, 0, (i>>1) & 3)[shape] for i in range(n)]
        for i in reversed(range(max(0, deny-1) if failed else n)):
            expected_events.append((i+1,16,tags[i]))
        assert [tuple(map(int, e.split(','))) for e in events] == expected_events, (case, deny, events)
        assert int(attempts) == (deny+1 if failed else n+2), (case, deny, attempts)
        assert status + ' ' + digest == ('0 0' if failed else expected), (case, deny, header, expected)
        assert observed == ('|' if failed else reads+'|'+parts), (case, deny, observed, reads, parts)
        if failed:
            denials += 1
        else:
            probes += len(reads.split())
            for part in parts.split():
                if part.split(',')[1] == '0': empty += 1
                else: nonempty += 1
        if (ix % 277 == 0 and amount < 2**63) or (deny >= 0 and n == 5):
            flags = [] if deny < 0 else ['--deny-allocation', str(deny)]
            answer = json.loads(sp.check_output([bins / 'nativeC', 'reference', source, 'equal_trace', *map(str, case), *flags]))
            assert answer == dict(status='ok' if status=='1' else 'err', result=int(digest) if status=='1' else None), (case, deny, answer)
            refs.append(dict(case=[*case, deny], result=answer))
    assert all(next(it, None) is None for it in streams)
    (out / 'reference.json').write_text(json.dumps(refs)+'\n')
    summary = dict(source=sp.check_output(['git','-C',CORE,'rev-parse','HEAD'],text=True).strip(),
                   rust_cases=len(cases), native_histories=len(trials), original_key_comparisons=probes,
                   borrowed_empty=empty, borrowed_nonempty=nonempty, allocation_refusals=denials,
                   reference=len(refs), typed_refusals=negative(bins,out))
    (out/'qualification.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
