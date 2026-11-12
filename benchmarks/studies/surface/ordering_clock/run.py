"""Time the 36 stable ordering decisions in existing qualification outputs."""
import argparse
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for


def build(source, directory):
    directory.mkdir()
    (directory/'generated.rs').write_bytes((source/'generated.rs').read_bytes())
    (directory/'clock.rs').write_bytes((HERE/'clock.rs').read_bytes())
    (directory/'observer.rs').write_text((source/'observer.rs').read_text() + '\ninclude!("clock.rs");\n')
    (directory/'main.rs').write_text('mod observer; fn main() { observer::clock(); }\n')
    worker, = source.glob('vive_*_worker.c')
    obj = directory/'worker.o'
    binary = directory/'clock'
    subprocess.run(['clang', '-O3', '-fexceptions', '-I', ROOT/'core/runtime', '-c', worker, '-o', obj], check=True)
    subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', '-C', 'link-arg='+str(obj),
                    directory/'main.rs', '-o', binary], check=True)
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    parser.add_argument('units', nargs='*', type=Path, help='reviewed-tuple directories from the ordering replay')
    args = parser.parse_args()
    if sys.platform == 'darwin':
        os.environ.setdefault('MACOSX_DEPLOYMENT_TARGET', '14.0')
    if args.out:
        output = args.out.resolve()
        output.mkdir(parents=True)
    else:
        output = Path(tempfile.mkdtemp(prefix='vive-ordering-'))
    print(f'Ordering artifacts in {output}', flush=True)
    if not args.units:
        lake = lake_for(ROOT/'core', None)
        subprocess.run([lake, 'build', 'vive', 'nativeC', 'declarations'], cwd=ROOT/'core', check=True)
        for style in ('fields', 'captured'):
            for phase in ('baseline', 'candidate'):
                subprocess.run([sys.executable, ROOT/f'surface/tests/host-ordering/{style}/runtime.py',
                                '--phase', phase, '--output', output/style, '--lake', lake], check=True)
        args.units = [output/'fields/source_accessor-inline-reviewed-tuple',
                      output/'fields/candidate-inline-reviewed-tuple', output/'captured/candidate-inline-reviewed-tuple']
    arms = [build(unit, output/str(i)) for i, unit in enumerate(args.units)]
    rng = random.Random(1112)
    samples = {str(unit): [] for unit in args.units}
    for block in range(20):
        order = list(zip(arms, args.units))
        rng.shuffle(order)
        witnesses = set()
        for binary, unit in order:
            elapsed, witness = subprocess.check_output([binary], text=True).split()
            witnesses.add(witness)
            if block:
                samples[str(unit)].append(int(elapsed)/(36*40_000))
        if len(witnesses) != 1:
            raise ValueError('ordering decision witnesses disagree')
    (output/'samples.json').write_text(json.dumps(samples)+'\n')
    print({key: median(values) for key, values in samples.items()})


if __name__ == '__main__':
    main()
