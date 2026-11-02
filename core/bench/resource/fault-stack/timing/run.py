"""Measure a compiled reference disposer against its parent in balanced process pairs."""
import argparse
import csv
import json
import os
from pathlib import Path
import random
import shlex
import statistics
import subprocess
import sys

SOURCE = Path(__file__).with_name('ReleaseBench.lean').resolve()
SHAPES = [('record', 8, 8192), ('buffer', 256, 256), ('compact', 256, 256),
          ('indexed', 256, 256), ('buffer', 4096, 24)]


def build(core, label, out, lean, cc, source=SOURCE):
    products = core.resolve() / '.lake/build'
    generated = out / f'{label}.c'
    obj = out / f'{label}.o'
    exe = out / label
    prefix = Path(subprocess.check_output([lean, '--print-prefix'], text=True).strip())
    env = {**os.environ, 'LEAN_PATH': str(products / 'lib/lean')}
    subprocess.run([lean, '-c', generated, source], cwd=source.parent, env=env, check=True)
    subprocess.run([cc, '-O3', '-DNDEBUG', '-I', prefix / 'include', '-c', generated, '-o', obj], check=True)
    # Link the same compiled Vive modules and Lean runtime as this checkout's nativeC.
    recipe = json.loads((products / 'bin/nativeC.trace').read_text())['log'][0]['message']
    cmd = shlex.split(recipe)[1:]
    if cmd[1] != '-o' or not cmd[3].endswith('NativeMain.c.o.export'):
        raise ValueError('unrecognized nativeC link command')
    cmd[2:4] = [str(exe), str(obj)]
    if sys.platform == 'darwin' and '-fuse-ld=lld' in cmd:
        # Use the host linker for Mach-O segment flags required by current dyld.
        cmd[0] = cc
        cmd.remove('-fuse-ld=lld')
    subprocess.run(cmd, cwd=core, check=True)
    return exe


def busy_ticks(cpu):
    key = f'cpu{cpu} '
    row = next(line.split() for line in Path('/proc/stat').read_text().splitlines() if line.startswith(key))
    return sum(int(row[i]) for i in (1, 2, 3, 6, 7, 8))


def observe(exe, shape):
    return tuple(map(int, subprocess.check_output([exe, *map(str, shape)], text=True).split()))


def measure(exes, sibling, out):
    accepted = {shape: [0, 0] for shape in SHAPES}
    offered = dict.fromkeys(SHAPES, 0)
    ratios = {shape: [] for shape in SHAPES}
    rng = random.Random(87013)
    with (out / 'timings.tsv').open('w') as output:
        log = csv.writer(output, delimiter='\t')
        log.writerow(['shape', 'n', 'reps', 'launch', 'first', 'sibling_ticks', 'accepted',
                      'old_ns', 'new_ns', 'digest'])
        for block in range(72):
            lineup = SHAPES.copy()
            rng.shuffle(lineup)
            for shape in lineup:
                count = accepted[shape]
                if sum(count) == 24:
                    continue
                first = (block + SHAPES.index(shape)) % 2 if count[0] == count[1] else count.index(min(count))
                order = ['stock', 'total'] if first == 0 else ['total', 'stock']
                start = busy_ticks(sibling)
                results = {name: observe(exes[name], shape) for name in order}
                ticks = busy_ticks(sibling) - start
                (old, digest), (new, candidate_digest) = results['stock'], results['total']
                if digest != candidate_digest:
                    raise ValueError(f'different release results for {shape}')
                offered[shape] += 1
                log.writerow([*shape, offered[shape], order[0], ticks, int(ticks == 0), old, new, digest])
                output.flush()
                if ticks == 0:
                    count[first] += 1
                    ratios[shape].append(new / old)
            if all(sum(count) == 24 for count in accepted.values()):
                break
    for shape in SHAPES:
        if accepted[shape] != [12, 12]:
            raise RuntimeError(f'incomplete pairs for {shape}: {accepted[shape]}')
        print(*shape, f'candidate/parent {statistics.median(ratios[shape]):.4f}')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('parent', type=Path)
    cli.add_argument('candidate', type=Path)
    cli.add_argument('out', type=Path)
    cli.add_argument('--sibling', required=True, type=int)
    cli.add_argument('--lean', default='lean')
    cli.add_argument('--cc', default='clang-18')
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    exes = {label: build(core, label, out, args.lean, args.cc)
            for label, core in [('stock', args.parent), ('total', args.candidate)]}
    measure(exes, args.sibling, out)


if __name__ == '__main__':
    main()
