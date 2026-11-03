"""Replay physical deque layouts against Rust 1.88 and the checked machine."""
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SHARED = HERE.parent / 'linked-extract'
sys.path.insert(0, str(SHARED))
from replay import run, tape, unpack


def branch(cap, size, front):
    high = front or cap
    if size <= high:
        return 'already contiguous'
    low, free = size - high, cap - size
    if high <= free:
        return 'shift low then high'
    if low <= free:
        return 'shift high then low'
    return 'rotate at free' if low < high else 'rotate at zero'


def check(issuer, out):
    out.mkdir()
    source = HERE / 'contiguous.vive'
    bins = issuer / '.lake/build/bin'
    checked = run([bins / 'vive', 'check', source]).strip()
    (out / 'unit.c').write_text(run([bins / 'nativeC', 'export', source, 'contiguous_case', 'vive_contiguous']))
    clients = []
    for name, flags in [('release', ['-O3']), ('fatal', ['-O2', '-DVV_COMPACT_SLOT_METADATA=1',
                       '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        client = out / name
        run([os.environ['CC'], *flags, '-std=c11', '-DVIVE_OWNER_TRACE_CAPACITY=128',
             '-Dvive_extract_case=vive_contiguous', '-I', issuer / 'runtime', '-I', out, SHARED / 'native.c', '-o', client])
        clients.append(client)
    rust = run([os.environ['RUSTC'], '--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    stock = out / 'stock'
    run([os.environ['RUSTC'], '--edition=2021', '-O', HERE / 'stock.rs', '-o', stock])

    def native(rows):
        image = tape(rows)
        normal, fatal = [run([client], image) for client in clients]
        assert normal == fatal
        return [unpack(line) for line in normal.splitlines()]

    stats = dict(histories=0, original_owners=0, setup_denials=0, next_allocation_denials=0, branches={})
    reference = []
    with (out / 'histories.tsv').open('w') as log:
        for cap in (0, 1, 2, 4, 8, 16, 32, 64):
            # At 64 cells the interval header fits in the reserved metadata.
            # Exercise contiguous, wrapped, almost full and full owning rings.
            sizes = range(cap+1) if cap < 64 else (2, 31, 49, 63, 64)
            cases = [(cap, n, front, reps, copies) for n in sizes
                     for front in (range(n+1) if cap < 64 else sorted({0, 1, n//2, n-1, n}))
                     for copies in (0, 1) for reps in (0, 1, 2)]
            images = run([stock], tape(cases)).splitlines()
            rows = native([(*case, -1) for case in cases])
            baseline = None
            denied = []
            for case, image, (frame, drops) in zip(cases, images, rows, strict=True):
                _, n, front, reps, copies = case
                attempts, ok, *words = frame
                assert ok and words == list(map(int, image.split())), (case, words, image)
                assert len(drops) == n and len({attempt for attempt, _ in drops}) == n
                assert words[6:] == [v for _, v in drops]
                if reps == 0:
                    baseline = (attempts, drops)
                else:
                    assert (attempts, drops) == baseline and words[3:6] == [cap, n, 0], case
                    label = branch(cap, n, front)
                    stats['branches'][label] = stats['branches'].get(label, 0) + 1
                stats['histories'] += 1
                stats['original_owners'] += n
                print(*case, -1, *frame, drops, file=log)
                if reps == 1 and copies == 0 and (stats['histories'] % 173 < 3 or cap <= 2):
                    reference.append((*case, 999, 1, len(words), *words))
                if reps == 2 and copies == 1 and front == n//2 and n in {0, cap//2, cap}:
                    for reject in range(attempts):
                        denied.append((case, reject, None, sorted(d for d in drops if d[0] < reject)))
                    denied.append((case, attempts, frame, drops))
            for (case, reject, expected, ids), (frame, drops) in zip(
                    denied, native([(*c, r) for c, r, _, _ in denied]), strict=True):
                assert frame == ([reject+1, 0] if expected is None else expected)
                assert sorted(drops) == sorted(ids)
                if expected is None:
                    stats['setup_denials'] += 1
                    if reject == 0 or reject % 5 == 2:
                        reference.append((*case, reject, 0, 0))
                else:
                    stats['next_allocation_denials'] += 1
                print(*case, reject, *frame, drops, file=log)
    ref = out / 'reference.tsv'
    ref.write_text(tape(reference))
    answer = run(['lean', '--run', SHARED / 'Reference.lean', source, ref, 'contiguous_case'])
    stats['reference'] = int(answer.split()[0])
    stats.update(source=run(['git', '-C', CORE, 'rev-parse', 'HEAD']).strip(),
                 issuer=run(['git', '-C', issuer, 'rev-parse', 'HEAD']).strip(), rust=rust, checked=checked)
    (out / 'qualification.json').write_text(json.dumps(stats, indent=2)+'\n')
    print(stats, flush=True)


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))
