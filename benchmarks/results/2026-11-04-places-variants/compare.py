"""Replay the checked-language comparison with two source trees and their built tools."""
import argparse
import csv
import itertools
import json
import re
import subprocess
import sys
import time
from pathlib import Path


CASES = {
    'btree': ('core/bench/btree-order/keys.vive', 'scheduled_replace'),
    'hash': ('core/bench/hash-bound/words.vive', 'rotate_map'),
    'map': ('core/bench/map-entry/identity.vive', 'key_identity'),
    'bmp': ('ports/ffmpeg/bmp/decode_header.vive', 'bmp_decode_header'),
    'rows': ('core/bench/mutable-records/swap.vive', 'record_case'),
}
ARMS = ('before', 'compiler', 'after')


def measure(command):
    start = time.perf_counter_ns()
    subprocess.run(command, stdout=subprocess.DEVNULL, check=True)
    return (time.perf_counter_ns() - start) / 1e6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before', type=Path)
    parser.add_argument('after', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--before-tools', type=Path)
    parser.add_argument('--after-tools', type=Path)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--rounds', type=int, default=18)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    before, after = args.before.resolve(), args.after.resolve()
    old = args.before_tools or before/'core/.lake/build/bin'
    new = args.after_tools or after/'core/.lake/build/bin'
    builds = [(before, old), (before, new), (after, new)]
    objects = []
    instrumented = []
    sizes = []
    scripts = Path(__file__).resolve().parent
    timings = {}
    orders = tuple(itertools.permutations(range(len(builds))))
    for case, (path, entry) in CASES.items():
        jobs = {'check': [], 'export': [], 'clang': []}
        for arm, (src, tools) in zip(ARMS, builds):
            symbol = f'vive_{arm}_{case}'
            c_file = out/f'{symbol}.c'
            obj = out/f'{symbol}.o'
            export = [tools/'nativeC', 'export', src/path, entry, symbol]
            with c_file.open('w') as output:
                subprocess.run(export, stdout=output, check=True)
            jobs['check'].append([tools/'vive', 'check', src/path])
            jobs['export'].append(export)
            jobs['clang'].append([args.cc, '-std=c11', '-O3', '-I', src/'core/runtime',
                                  '-c', c_file, '-o', obj])
            objects.append(obj)
            counted = out/f'{symbol}-counted.o'
            subprocess.run([*jobs['clang'][-1][:-2], '-include', scripts/'allocations.h',
                            '-o', counted], check=True)
            instrumented.append(counted)
        for phase, commands in jobs.items():
            for cmd in commands:
                measure(cmd)
            rows = []
            for sample in range(args.rounds):
                times = {}
                for arm in orders[sample % len(orders)]:
                    times[ARMS[arm]] = measure(commands[arm])
                rows.append(times)
            timings[f'{case}/{phase}'] = rows
        for arm in ARMS:
            obj = out/f'vive_{arm}_{case}.o'
            if sys.platform == 'darwin':
                size = subprocess.check_output(['size', '-m', obj], text=True)
                text_bytes = re.search(r'Section \(__TEXT, __text\): (\d+)', size).group(1)
            else:
                size = subprocess.check_output(['size', '-A', obj], text=True)
                text_bytes = re.search(r'^\.text\s+(\d+)', size, re.M).group(1)
            sizes.append((case, arm, text_bytes))
        print(case, flush=True)
    (out/'compiler.json').write_text(json.dumps(timings, indent=1) + '\n')
    with (out/'code-size.csv').open('w') as report:
        writer = csv.writer(report, lineterminator='\n')
        writer.writerow(['case', 'arm', 'text_bytes'])
        writer.writerows(sizes)
    counts = out/'allocation-counts'
    subprocess.run([args.cc, '-std=c11', '-O3', '-DCOUNT_ALLOCATIONS', scripts/'clock.c',
                    *instrumented, '-o', counts], check=True)
    with (out/'allocations.csv').open('w') as report:
        subprocess.run([counts], stdout=report, check=True)
    native_times(out, args.cc, objects)


def native_times(out, cc, objects):
    clock = Path(__file__).with_name('clock.c')
    for name, order in [('native', objects), ('native-reversed', list(reversed(objects)))]:
        binary = out/(name + '-clock')
        subprocess.run([cc, '-std=c11', '-O3', clock, *order, '-o', binary], check=True)
        with (out/(name + '.csv')).open('w') as report:
            csv.writer(report, lineterminator='\n').writerow(
                ['case', 'round', 'calls', *(f'{arm}_ns' for arm in ARMS), 'checksum'])
            report.flush()
            subprocess.run([binary], stdout=report, check=True)


if __name__ == '__main__':
    main()
