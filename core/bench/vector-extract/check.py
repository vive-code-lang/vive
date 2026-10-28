"""Compare bounded extraction and whole-vector mutable retention with Rust 1.88."""
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MASK = 2**64 - 1


def fold(h, x):
    return (h * 33 + x) & MASK


def model(case, deny=-1):
    n, first, end, limit, mode, stop, shape = case
    tags = [i if not shape else i & 3 for i in range(n)]
    if 0 <= deny <= n:
        return 0, 0, deny + 1, [], [], [(i, 16, tags[i - 1]) for i in range(deny - 1, 0, -1)]
    visits, removed = [], []
    phase = 3 if first > end or end > n else 1
    removal_hash = 7
    if phase == 1:
        for i in range(first, end):
            if len(removed) == limit:
                break
            step = len(visits)
            visits.append((i + 1, tags[i]))
            tags[i] ^= 256
            if step + 1 == stop:
                phase = 2
                break
            if (False, True, tags[i] & 1 == 0, (tags[i] + step) & 3 == 1)[mode]:
                removed.append(i + 1)
                removal_hash = fold(removal_hash, tags[i])
    kept = [i + 1 for i in range(n) if i + 1 not in removed]
    h = 7
    for v in (phase, len(visits), len(removed), removal_hash, len(kept), n + 3):
        h = fold(h, v)
    for i in reversed(kept):
        h = fold(h, tags[i - 1])
    return 1, h, n + 1, visits, kept, [(i, 16, tags[i - 1]) for i in [*removed, *reversed(kept)]]


def tape(cases):
    return ''.join(' '.join(map(str, case)) + '\n' for case in cases)


def tuples(s):
    return [tuple(map(int, x.split(','))) for x in s.split()]


def check_refusals(bins, out):
    module = os.path.relpath(CORE / 'std/vector_retain.vive', out)
    fixtures = {
        'live-probe': ('live read span or reference', '''proc bad in scan:VectorRetain<word> ok = err =
  locals view:ref<VectorRetain<word>> r:ref<word> visit:VectorRetainVisit<word> item:word
  ref.local view scan
  call vector_retain_probe<word> view r else empty
  call vector_retain_visit<word> scan visit item -> held failed
held:
  fault
failed:
  drop r
empty:
  drop view
  return ok
end'''),
        'finish-pending': ('is not definitely live', '''proc bad in scan:VectorRetain<word> ok = err =
  locals visit:VectorRetainVisit<word> item:word vec:Vector<word>
  call vector_retain_visit<word> scan visit item else empty
  call vector_retain_finish<word> scan vec -> bad bad
bad:
  fault
empty:
  return ok
end'''),
        'abandoned-visit': ('no implicit disposer', '''proc bad in visit:VectorRetainVisit<word> ok - err -
  drop visit
  return ok
end'''),
        'forge-visit': ('private to its module', '''proc bad in cursor:compact<word> left:word visit?:VectorRetainVisit<word> ok visit err cursor left
  pack visit cursor left
  return ok
end'''),
        'open-visit': ('private to its module', '''proc bad in visit:VectorRetainVisit<word> cursor?:compact<word> left?:word ok cursor left err visit
  unpack visit cursor left
  return ok
end'''),
        'private-bound': ('private to its module', '''proc bad in visit:ref<VectorRetainVisit<word>> ok = err =
  locals bound:ref<word>
  ref.field bound visit left
  drop bound
  return ok
end''')}
    for name, (reason, source) in fixtures.items():
        path = out / (name + '.vive')
        path.write_text('import ' + module + '\n' + source + '\n')
        result = sp.run([bins / 'vive', 'check', path], capture_output=True, text=True)
        (out / (name + '.stderr')).write_text(result.stderr)
        assert result.returncode == 1 and reason in result.stderr, (name, result.stderr)
    return list(fixtures)


def run(out, issuer):
    out.mkdir()
    bins = issuer / '.lake/build/bin'
    source = HERE / 'range.vive'
    (out / 'checked.stdout').write_bytes(sp.check_output([bins / 'vive', 'check', source]))
    unit = sp.check_output([bins / 'nativeC', 'export', source, 'extract_range', 'vive_extract'], text=True)
    name = sp.check_output(['lean', '--run', HERE.parent / 'slice-match/query-only/Worker.lean',
                            source, 'extract_range', 'mark'], text=True).strip()
    pattern = rf'(static inline (?:bool|int) {name}\(vv_owner \*restrict a0,[^\n]+\) \{{)'
    observed, count = re.subn(pattern, r'\1\n  record_visit(a0);', unit)
    assert count == 1, (name, [s for s in unit.splitlines() if name + '(' in s][:3])
    for arm, text in [('pristine', unit), ('observed', observed)]:
        dest = out / arm
        dest.mkdir()
        (dest / 'unit.c').write_text(text)
        flags = ['-DPRISTINE'] if arm == 'pristine' else []
        sp.run([os.environ['CC'], '-std=c11', '-O2', '-fsanitize=address,undefined',
                '-fno-sanitize-recover=all', *flags, '-I', CORE / 'runtime', '-I', dest,
                HERE / 'host.c', '-o', dest / 'native'], check=True)
    sp.run([os.environ['RUSTC'], '--edition=2021', '-O', HERE / 'stock.rs', '-o', out / 'stock'], check=True)

    cases = []
    for n in (0, 1, 4, 9, 17, 31):
        ranges = sorted({(0, n), (n // 2, n), (min(1, n), max(0, n - 1)), (n // 2, n // 2),
                         (n + 1, n), (0, n + 1)})
        for (first, end), limit, mode, stop, shape in product(ranges, sorted({0, 1, 3, n + 1}),
                                                               range(4), (0, 1, 3), range(2)):
            cases.append((n, first, end, limit, mode, stop, shape))
    stock_cases = [(*c, 0) for c in cases]
    retain = [(*c, 1) for c in cases if c[1] == 0 and c[2] == c[0] and c[3] > c[0]]
    stock_cases.extend(retain)
    (out / 'rust-cases.tsv').write_text(tape(stock_cases))
    raw = sp.check_output([out / 'stock'], text=True, input=tape(stock_cases))
    (out / 'stock.tsv').write_text(raw)
    for row, (*case, _) in zip(raw.splitlines(), stock_cases, strict=True):
        h, *drops = row.split()
        _, digest, _, _, _, expected = model(case)
        assert int(h) == digest and tuples(' '.join(drops)) == [(i-1, t) for i, _, t in expected], (case, row)
    trials = [(*c, -1) for c in cases]
    trials.extend((n, n//2, n, n+1, 2, 0, 1, d) for n in (0, 1, 9, 31) for d in range(n+2))
    (out / 'cases.tsv').write_text(tape(trials))
    streams = []
    for arm in ('pristine', 'observed'):
        rows = sp.check_output([out / arm / 'native'], text=True, input=tape(trials))
        (out / (arm + '.tsv')).write_text(rows)
        streams.append(rows.splitlines())
    addresses, refusals, refs = 0, 0, []
    for ix, ((*case, deny), plain, seen) in enumerate(zip(trials, *streams, strict=True)):
        ok, h, attempts, visits, kept, drops = model(case, deny)
        read, survivors, physical = seen.split('|')
        assert plain == '|' + survivors + '|' + physical, (case, deny, plain, seen)
        status, digest, count, *events = physical.split()
        assert (int(status), int(digest), int(count)) == (ok, h, attempts), (case, deny, seen, h)
        assert tuples(read) == visits and list(map(int, survivors.split())) == kept, (case, deny, seen)
        assert tuples(' '.join(events)) == drops, (case, deny, events, drops)
        addresses += len(visits)
        refusals += not ok
        if ix % 59 == 0 or deny >= 0 and case[0] == 9:
            flags = [] if deny < 0 else ['--deny-allocation', str(deny)]
            ref = json.loads(sp.check_output([bins / 'nativeC', 'reference', source, 'extract_range',
                                              *map(str, case), *flags]))
            assert ref == dict(status='ok' if ok else 'err', result=h if ok else None), (case, deny, ref)
            refs.append(dict(case=[*case, deny], result=ref))
    (out / 'reference.json').write_text(json.dumps(refs) + '\n')
    summary = dict(source=sp.check_output(['git', '-C', CORE, 'rev-parse', 'HEAD'], text=True).strip(),
                   issuer=sp.check_output(['git', '-C', issuer, 'rev-parse', 'HEAD'], text=True).strip(),
                   rust_extract_if=len(cases), rust_retain_mut=len(retain), native_histories=len(trials),
                   original_payload_visits=addresses, allocation_refusals=refusals, references=len(refs),
                   typed_refusals=check_refusals(bins, out))
    (out / 'qualification.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(summary)


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
