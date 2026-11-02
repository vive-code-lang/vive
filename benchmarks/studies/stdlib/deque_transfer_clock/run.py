"""Run a complete wrapped-deque lifecycle using the original two-arm clock."""
import argparse
import gzip
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from clock import grade
from prepare import KINDS, arguments, build, operator, restore

ORIGINAL = HERE / 'original'
QUICK = ('ring_word', 4096, 3, 'clock-first')


def grade_ring(directory, source, lifecycle):
    report = grade(directory, 'ring', lambda kind, n, mode: source.model(n, mode)[0])
    lifecycle.write_ratios(directory, 'ring')
    report['ratio_rows'] = len((directory / 'ring-ratios.tsv').read_text().splitlines()) - 1
    return report


def history(source, lifecycle):
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp)
        for name in ('ring-samples.jsonl', 'ring-groups.jsonl', 'ring-protocol.json'):
            (output / name).write_bytes(gzip.decompress((ORIGINAL / (name + '.gz')).read_bytes()))
        report = grade_ring(output, source, lifecycle)
        if (output / 'ring-ratios.tsv').read_bytes() != gzip.decompress((ORIGINAL / 'ring-ratios.tsv.gz').read_bytes()):
            raise ValueError('source sampler differs from the original paired ratios')
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    parser.add_argument('--profile', choices=('quick', 'original'), default='quick')
    parser.add_argument('--cpu', type=int, help='one Linux CPU with an SMT sibling')
    parser.add_argument('--target-ms', type=int, help='calibrated child duration')
    parser.add_argument('--history-only', action='store_true')
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    repo, cache = args.repo.resolve(), args.cache.resolve()
    root = restore(repo, cache)
    source, lifecycle = operator(root)
    if args.history_only:
        print(json.dumps({'historical': history(source, lifecycle)}))
        return
    _, products = build(repo, cache, (args.issuers or cache).resolve(), args.lake, args.cc, args.rustc)
    plan = json.loads(gzip.decompress((ORIGINAL / 'ring-protocol.json.gz').read_bytes()))
    cases = [tuple(x) for x in plan['cases']] if args.profile == 'original' else [QUICK]
    target_ms = args.target_ms or (plan['target_ms'] if args.profile == 'original' else 35)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as tmp:
        output = (args.artifacts or Path(tmp)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        for program in products.iterdir():
            (output / program.name).symlink_to(program)
        if args.profile == 'original':
            lifecycle.check(output, source.HERE, KINDS, range(10), source.model, 'ring', source.storage_counts)
        lifecycle.measure(output, cpu, cases, lambda kind, n, mode: source.model(n, mode)[0], target_ms,
                          modes=lifecycle.ARMS, seed=plan['seed'], name='ring')
        report = grade_ring(output, source, lifecycle)
        report.update(profile=args.profile, cpu=cpu)
        (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report))


if __name__ == '__main__':
    main()
