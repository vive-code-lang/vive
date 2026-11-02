"""Measure the contiguous occupancy move in the released prepared ring reserve."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
from trace import observe
from benchmarks.studies.stdlib.ring_reserve_clocks.products import LAYOUTS, programs
from benchmarks.studies.stdlib.ring_reserve_clocks.run import functional, scored
from benchmarks.studies.stdlib.ring_reserve_counts.run import owners


def controlled(args, ordinary, kind, layouts, work):
    source = args.cache / 'products/after' / kind / 'checked/timed.o'
    roots = {role: {} for role in ('tail', 'ordinary', 'rust')}
    for layout in layouts:
        folder = work / kind / layout
        folder.mkdir(parents=True, exist_ok=True)
        exe = folder / 'program'
        group = ordinary / kind
        spacing = [group / 'spacing.o'] if layout == 'clock-padded' else []
        subprocess.run([args.cc, group / 'checked/clock.o', *spacing, source, work / 'dense_tail.o',
                        '-Wl,--wrap=main,--wrap=ring_start,--wrap=ring_stop,--wrap=memmove', '-o', exe], check=True)
        for role in ('ordinary', 'tail'):
            roots[role][layout] = folder / role
            roots[role][layout].symlink_to(exe)
        roots['rust'][layout] = group / 'rust' / layout
    return roots


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=ROOT)
    p.add_argument('--cache', type=Path, default=Path(tempfile.gettempdir()) / 'vive-ring-reserve-clocks',
                   help='the original ring build cache, including reserve-clocks and products')
    p.add_argument('--lake', default='lake')
    p.add_argument('--cc', default='clang-18')
    p.add_argument('--rustc', default='rustc')
    for stage in ('exact', 'sparse', 'before', 'after'):
        p.add_argument('--' + stage + '-core', type=Path)
    p.add_argument('--cpu', type=int)
    p.add_argument('--full', action='store_true', help='two payloads, two link placements, two seeds, eight paired blocks')
    p.add_argument('--trace', action='store_true', help='record the real libc allocation and copy calls at the clock markers')
    p.add_argument('--check', action='store_true', help='verify the controlled and ordinary programs without elapsed clocks')
    p.add_argument('--out', type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    args.products = None
    args.cpu = min(os.sched_getaffinity(0)) if args.cpu is None else args.cpu
    siblings = Path(f'/sys/devices/system/cpu/cpu{args.cpu}/topology/thread_siblings_list').read_text().strip()
    args.sibling, = {int(s) for s in siblings.replace('-', ',').split(',')} - {args.cpu}
    os.sched_setaffinity(0, {args.cpu})
    after = programs(args, 'after')
    layouts = LAYOUTS if args.full else ('clock-first',)
    kinds = ('word', 'owner') if args.full else ('word',)
    result = dict(cpu=args.cpu, sibling=args.sibling, ownership=owners(after), frames={}, clocks={}, traces=[])
    with tempfile.TemporaryDirectory(prefix='dense-ring-') as tmp:
        work = Path(tmp)
        subprocess.run([args.cc, '-O3', '-c', HERE / 'dense_tail.c', '-o', work / 'dense_tail.o'], check=True)
        for kind in kinds:
            roots = controlled(args, after, kind, layouts, work)
            result['frames'][kind] = functional(roots, [(65536, 1, layout) for layout in layouts])
            if not args.check:
                for seed in ((93247, 93337) if args.full else (93247,)):
                    for other in ('ordinary', 'rust'):
                        cases = [(other, 65536, 1, layout) for layout in layouts]
                        result['clocks'][f'{kind}/{other}/{seed}'] = scored(
                            args, roots, cases, 'tail', seed, (100 if args.full else 25) * 1_000_000,
                            8 if args.full else 2)
        if args.trace:
            stages = ('exact', 'sparse', 'before', 'after') if args.full else ('after',)
            for stage in stages:
                source = programs(args, stage)
                roles = ('checked', 'rust') if stage == 'after' else ('checked',)
                for role in roles:
                    for kind in kinds:
                        exe = source / kind / role / 'clock-first'
                        for op in ((1, 2) if args.full else (1,)):
                            value = int(subprocess.check_output([exe, '65536', str(op), '1'], text=True).split()[0])
                            runs = (1, 16) if op == 1 and stage in ('before', 'after') else (1,)
                            for calls in runs:
                                row = observe(exe, op, calls, value)
                                result['traces'].append(dict(stage=stage, role=role, kind=kind, **row))
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with (gzip.open if args.out.suffix == '.gz' else open)(args.out, 'wt') as f:
            json.dump(result, f, separators=(',', ':'))
            f.write('\n')
    print(json.dumps(dict(complete_frames=sum(map(len, result['frames'].values())),
                          paired_groups=sum(sum(g['accepted'] for g in v['groups']) for v in result['clocks'].values()),
                          traced_regions=sum(r['calls'] for r in result['traces']))))


if __name__ == '__main__':
    main()
