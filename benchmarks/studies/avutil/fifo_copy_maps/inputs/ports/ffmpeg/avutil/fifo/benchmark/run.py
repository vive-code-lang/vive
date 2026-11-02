"""Measure resident FFmpeg stream-index, frame-pointer and audio FIFO exchanges on Linux."""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from avutil.rational.benchmark.run import call, check_outputs, cpu_ticks, utc, write_rows

CASES = ('stream_index', 'frame_pointer', 's16_stereo_97', 's16_stereo_1024',
         'fltp_stereo_97', 'fltp_stereo_1024')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arm', action='append', nargs=2, metavar=('NAME', 'BINARY'), required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--sibling', type=int, required=True)
    parser.add_argument('--batches', type=Path)
    args = parser.parse_args()
    arms = dict(args.arm)
    if 'stock' not in arms or len(arms) not in (2, 3) or len(arms) != len(args.arm):
        parser.error('supply stock and one or two checked arms')
    os.sched_setaffinity(0, {args.cpu})
    cpus = (args.cpu, args.sibling)
    start, ticks, load = utc(), cpu_ticks(cpus), os.getloadavg()
    pilots, batches, rows = [], {}, []
    if args.batches:
        batches = json.loads(args.batches.read_text())['batches']
    else:
        for op, name in enumerate(CASES):
            group = [dict(operation=name, arm=arm, **call(exe, op, 2048, args.cpu)) for arm, exe in arms.items()]
            check_outputs(group)
            pilots.extend(group)
            # The faster arm gets approximately 16 ms per observation.
            blocks = round(32_000_000 / min(r['wall_ns'] for r in group))
            batches[name] = max(1, min(4096, blocks)) * 1024
    for pair in range(12):
        for step in range(len(CASES)):
            op = (pair + step) % len(CASES)
            name = CASES[op]
            group = []
            for order in range(len(arms)):
                arm = list(arms)[(pair + op + order * (-1 if pair & 1 else 1)) % len(arms)]
                row = call(arms[arm], op, batches[name], args.cpu)
                group.append(dict(sequence=len(rows)+len(group)+1, pair=pair, order=order,
                                  operation=name, arm=arm, **row))
            check_outputs(group)
            rows.extend(group)
    summary = {}
    for name in CASES:
        groups = [{r['arm']:r['wall_ns'] for r in rows if r['pair'] == n and r['operation'] == name}
                  for n in range(12)]
        ns = {arm: statistics.median(g[arm] / batches[name] for g in groups) for arm in arms}
        ratios = {}
        for i, arm in enumerate(arms):
            for prev in list(arms)[:i]:
                paired = [g[arm]/g[prev] for g in groups]
                lo, _, hi = statistics.quantiles(paired, n=4, method='inclusive')
                ratios[f'{arm}/{prev}'] = dict(median=statistics.median(paired), iqr=[lo,hi])
        summary[name] = dict(ns_exchange=ns, paired=ratios)
    report = dict(utc_start=start, utc_end=utc(), cpu=args.cpu, sibling=args.sibling,
                  ticks_before=ticks, ticks_after=cpu_ticks(cpus), load_before=load, load_after=os.getloadavg(),
                  host=platform.uname()._asdict(), arms=arms, batches=batches, children=len(rows), summary=summary)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    write_rows(args.out/'samples.tsv', rows)
    if pilots:
        write_rows(args.out/'pilots.tsv', pilots)


if __name__ == '__main__':
    main()
