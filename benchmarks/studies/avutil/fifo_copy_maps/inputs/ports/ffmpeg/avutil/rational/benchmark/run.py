"""Time stock and checked FFmpeg public rational calls on one Linux CPU."""
import argparse
import csv
import datetime
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess

OPERATIONS = ('av_reduce', 'av_mul_q', 'av_div_q', 'av_add_q', 'av_sub_q', 'av_d2q',
              'av_nearer_q', 'av_find_nearest_q_idx', 'av_q2intfloat', 'av_gcd_q')
FIELDS = ('pid', 'cpu_begin', 'cpu_end', 'iterations', 'wall_ns', 'thread_ns', 'utc_begin_ns',
          'utc_end_ns', 'voluntary_switches', 'involuntary_switches', 'warm_sum', 'result_sum')


def cpu_ticks(cpus):
    lines = Path('/proc/stat').read_text().splitlines()
    return {str(cpu): list(map(int, next(s for s in lines if s.startswith(f'cpu{cpu} ')).split()[1:]))
            for cpu in cpus}


def call(program, op, iterations, cpu):
    values = subprocess.check_output([program, str(op), str(iterations)], text=True).split()
    row = dict(zip(FIELDS, map(int, values), strict=True))
    if (row['cpu_begin'], row['cpu_end'], row['iterations']) != (cpu, cpu, iterations):
        raise ValueError(row)
    return row


def check_outputs(rows):
    assert len({(r['warm_sum'], r['result_sum']) for r in rows}) == 1


def utc():
    return datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds')


def write_rows(path, rows):
    with path.open('w') as sink:
        writer = csv.DictWriter(sink, fieldnames=list(rows[0]), delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def summarize(rows, names, batches):
    out = {}
    for name, iterations in zip(OPERATIONS, batches):
        selected = [r for r in rows if r['operation'] == name]
        groups = [{r['arm']: r['wall_ns'] for r in selected if r['pair'] == block} for block in range(12)]
        ns = {arm: statistics.median(g[arm] / iterations for g in groups) for arm in names}
        ratios = {}
        for index, later in enumerate(names):
            for earlier in names[:index]:
                paired = [g[later] / g[earlier] for g in groups]
                low, _, high = statistics.quantiles(paired, n=4, method='inclusive')
                ratios[f'{later}/{earlier}'] = dict(median=statistics.median(paired), iqr=[low, high])
        out[name] = dict(iterations=iterations, ns_call=ns, paired_ratio=ratios)
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--arm', action='append', nargs=2, metavar=('NAME', 'BINARY'), required=True)
    cli.add_argument('--cpu', type=int, required=True)
    cli.add_argument('--sibling', type=int, required=True)
    cli.add_argument('--out', type=Path, required=True)
    cli.add_argument('--batches', type=Path, help='reuse a previous report’s sample counts')
    a = cli.parse_args()
    arms = dict(a.arm)
    if len(arms) not in (2, 4) or len(arms) != len(a.arm):
        cli.error('supply two or four uniquely named arms')
    names = list(arms)
    cpus = (a.cpu, a.sibling)
    os.sched_setaffinity(0, {a.cpu})
    start, load0, ticks0 = utc(), os.getloadavg(), cpu_ticks(cpus)
    pilots, rows, batches = [], [], []
    if a.batches:
        prior = json.loads(a.batches.read_text())
        batches = ([prior['batch_sizes'][name] for name in OPERATIONS] if 'batch_sizes' in prior else
                   [prior['summary'][name]['iterations'] for name in OPERATIONS])
    else:
        for op, name in enumerate(OPERATIONS):
            group = [dict(operation=name, arm=arm, **call(program, op, 65536, a.cpu)) for arm, program in arms.items()]
            check_outputs(group)
            pilots.extend(group)
            cycles = round(64 * 20_000_000 / min(r['wall_ns'] for r in group))
            batches.append(max(64, min(4096, cycles)) * 1024)
    order = (0, 1) if len(names) == 2 else (0, 1, 3, 2)
    for block in range(12):
        for step in range(len(OPERATIONS)):
            op = (step + block) % len(OPERATIONS)
            group = []
            for position, offset in enumerate(order):
                arm = names[(offset + block + op) % len(names)]
                row = call(arms[arm], op, batches[op], a.cpu)
                group.append(dict(sequence=len(rows) + len(group) + 1, pair=block,
                                  operation=OPERATIONS[op], arm=arm, order=position, **row))
            check_outputs(group)
            rows.extend(group)
    ticks1, load1, end = cpu_ticks(cpus), os.getloadavg(), utc()
    report = dict(utc_start=start, utc_end=end, affinity=[a.cpu], sibling=a.sibling, arms=arms,
                  host=platform.uname()._asdict(), load_before=load0, load_after=load1,
                  cpu_ticks_before=ticks0, cpu_ticks_after=ticks1, samples=len(rows),
                  rng_seed=4625223, batch_sizes=dict(zip(OPERATIONS, batches)),
                  summary=summarize(rows, names, batches))
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out/'result.json').write_text(json.dumps(report, indent=2) + '\n')
    write_rows(a.out/'samples.tsv', rows)
    if pilots:
        write_rows(a.out/'pilots.tsv', pilots)


if __name__ == '__main__':
    main()
