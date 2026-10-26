import argparse
import csv
import itertools
import json
import random
import resource
import subprocess
import time
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument('--stock', type=Path, required=True)
p.add_argument('--serial', type=Path, required=True)
p.add_argument('--parallel', type=Path, required=True)
p.add_argument('--fixtures', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
p.add_argument('--cpus', default='72,74', help='taskset mask of two physical cores')
args = p.parse_args()
bins = {name: getattr(args, name) for name in ('stock', 'serial', 'parallel')}
cases = ('short', 'medium', 'large')
affinity = args.cpus
rng = random.Random(20261031)
orders = {}
for case in cases:
    orders[case] = list(itertools.permutations(bins)) * 4
    rng.shuffle(orders[case])

def command(name, case):
    return ['taskset', '-c', affinity, str(bins[name]), '-v', 'error', '-y',
            '-threads:v', '1', '-f', 'matroska', '-i', str(args.fixtures / (case + '.mkv')),
            '-map', '0:v:0', '-an', '-c:v', 'mpeg4', '-bf', '2', '-g', '12',
            '-q:v', '3', '-threads:v', '1', '-f', 'matroska', '-']

def run(name, case):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    result = subprocess.run(command(name, case), stdin=subprocess.DEVNULL,
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    wall = time.perf_counter_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if result.returncode:
        raise RuntimeError((name, case, result.returncode, result.stderr.decode(errors='replace')))
    return wall, round((after.ru_utime-before.ru_utime)*1e9), round((after.ru_stime-before.ru_stime)*1e9)

args.output.mkdir(parents=True, exist_ok=False)
(args.output / 'commands.json').write_text(json.dumps({case: {arm: command(arm, case) for arm in bins} for case in cases}, indent=2) + '\n')
for case in cases:
    for arm in bins:
        run(arm, case)
with (args.output / 'rows.tsv').open('w', newline='', buffering=1) as file:
    writer = csv.writer(file, delimiter='\t')
    writer.writerow(('block', 'case', 'position', 'arm', 'wall_ns', 'user_ns', 'system_ns'))
    for block in range(24):
        order = list(cases)
        rng.shuffle(order)
        for case in order:
            for position, arm in enumerate(orders[case][block], 1):
                writer.writerow((block + 1, case, position, arm, *run(arm, case)))
