"""Build the three original overlap subjects and both link orders from Git."""
import argparse
import fcntl
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1] / 'core/footprints'))
from objects import git_files, issuer_source

PINS = json.loads((HERE / 'sources.json').read_text())
BENCH = Path('core/bench/slice-range-transforms')
WORKER = Path('core/bench/slice-match/query-only/Worker.lean')
FLAGS = ['-O3', '-march=x86-64-v3']
SYMBOLS = [('vector_swap_with_slice', 'xatu_separate'),
           ('vector_swap_disjoint_slices', 'xatu_disjoint'),
           ('vector_copy_within_words', 'xatu_copy')]


def stage(cache, treatments, repo=ROOT):
    roles = ['scalar', *treatments]
    cores = {role: issuer_source(role, PINS[role]['issuer'], cache / 'issuers', repo)
             for role in roles}
    for role in roles:
        dest = cache / 'inputs' / role
        if not (dest / BENCH / 'trace.vive.in').is_file():
            files = ['core/std', str(WORKER)]
            files.extend(str(BENCH / name) for name in ('client.py', 'model.py', 'cost.cpp', 'trace.vive.in'))
            git_files(repo, PINS[role]['source'], files, dest)
    observer = cache / 'observer' / BENCH
    if not (observer / 'fresh.py').is_file():
        files = [str(BENCH / name) for name in ('fresh.py', 'fresh-clock.c', 'cost.cpp', 'model.py')]
        git_files(repo, PINS['observer'], files, cache / 'observer')
    return cores, observer


def build_profile(cache, role, core, lake):
    cost = cache / 'cost' / role / 'word'
    if (cost / 'ready').is_file():
        return cost.parent
    cost.mkdir(parents=True, exist_ok=True)
    source = cache / 'inputs' / role
    spec = importlib.util.spec_from_file_location('range_client', source / BENCH / 'client.py')
    client = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(client)
    trace = client.make(cost, 'word')
    native = core / '.lake/build/bin/nativeC'
    if not native.is_file():
        subprocess.run([lake, 'build', 'nativeC'], cwd=core, check=True)
    unit = subprocess.check_output([native, 'export', trace, 'ranges', 'vive_ranges'], text=True)
    (cost / 'pristine.c').write_text(unit)
    for procedure, symbol in SYMBOLS:
        label = subprocess.check_output([lake, 'env', 'lean', '--run', source / WORKER,
                                        trace, 'ranges', procedure], cwd=core, text=True).strip()
        unit, uses = re.subn(r'\b' + label + r'\(', symbol + '(', unit)
        unit, forms = re.subn(r'static inline (bool|int) ' + symbol + r'\(',
                              r'__attribute__((noinline)) \1 ' + symbol + '(', unit)
        if uses < 3 or forms != 2:
            raise RuntimeError(f'{role} could not outline {procedure}: {uses} uses, {forms} forms')
    outlined = cost / 'outlined.c'
    outlined.write_text(unit)
    subprocess.run(['/usr/bin/clang-18', *FLAGS, '-std=c11', '-I', core / 'runtime',
                    '-c', outlined, '-o', cost / 'vive.o'], check=True)
    subprocess.run(['/usr/bin/clang++-18', *FLAGS, '-std=c++20', '-stdlib=libstdc++',
                    '-c', source / BENCH / 'cost.cpp', '-o', cost / 'clang.o'], check=True)
    (cost / 'ready').touch()
    return cost.parent


def prepare(cache, treatments, repo=ROOT, lake='lake'):
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / 'prepare.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        cores, observer = stage(cache, treatments, repo)
        for treatment in treatments:
            products = cache / 'products' / treatment
            if (products / 'controls.json').is_file():
                continue
            before = build_profile(cache, 'scalar', cores['scalar'], lake)
            after = build_profile(cache, treatment, cores[treatment], lake)
            products.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=products.parent) as tmp:
                linked = Path(tmp) / 'linked'
                subprocess.run([sys.executable, observer / 'fresh.py', before, after,
                                cores['scalar'], cores[treatment], linked], check=True)
                index = linked / 'subjects.json'
                subjects = {name: str(products / name) for name in json.loads(index.read_text())}
                index.write_text(json.dumps(subjects, indent=2) + '\n')
                linked.rename(products)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, required=True)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--stage-only', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--treatment', choices=('word-only', 'general-scalar', 'both'), default='word-only')
    args = parser.parse_args()
    treatments = ['word-only', 'general-scalar'] if args.treatment == 'both' else [args.treatment]
    if args.stage_only:
        stage(args.cache.resolve(), treatments, args.repo)
    else:
        prepare(args.cache.resolve(), treatments, args.repo, args.lake)
