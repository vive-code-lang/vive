"""Build the original map-filter root and outlined native subjects."""
import argparse
import fcntl
import importlib.util
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1] / 'core/footprints'))
from objects import git_files, issuer_source

SOURCE = '4a5ab8e661b9bea6f4f91d6aba737ee4ec625cfd'
ISSUER = '943f4c94ac3f81b201289ef0a77371a2e84fe7ff'
BENCH = Path('core/bench/map-filter')
WORKER = Path('core/bench/slice-match/query-only/Worker.lean')
READER = Path('core/bench/owned-vector/scoped_ir.py')
MARKER = 'xatu_map_filter_region'
ROOT_SYMBOL = 'vive_map_cost'
FLAGS = ['-O3', '-march=x86-64-v3']
CC, CXX = '/usr/bin/clang-18', '/usr/bin/clang++-18'


def module(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def stage(cache, repo=ROOT, issuer=ISSUER, provider=SOURCE):
    core = issuer_source('map-filter', issuer, cache / 'issuers', repo)
    if not (core / 'FrontendMain.lean').is_file():
        git_files(repo, issuer, ['core/FrontendMain.lean'], core.parent)
    source = cache / 'source'
    if not (source / WORKER).is_file():
        files = [str(READER)]
        files.extend(str(BENCH / name) for name in ('measure.py', 'client.py', 'cost.cpp', 'cost.vive.in', 'workload.vive.in'))
        git_files(repo, SOURCE, files, source)
        git_files(repo, provider, ['core/std', str(WORKER)], source)
    return core, source


def prepare(cache, repo=ROOT, lake='lake', issuer=ISSUER, provider=SOURCE):
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / 'prepare.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        core, source = stage(cache, repo, issuer, provider)
        products = cache / 'products'
        if (products / 'ready').is_file():
            return core, source, products
        bins = core / '.lake/build/bin'
        if not all((bins / name).is_file() for name in ('nativeC', 'vive')):
            subprocess.run([lake, 'build', 'nativeC', 'vive'], cwd=core, check=True)
        client = module('filter_client', source / BENCH / 'client.py')
        products.mkdir(exist_ok=True)
        driver = products / 'driver.o'
        subprocess.run([CC, *FLAGS, '-std=c11', '-c', HERE / 'driver.c', '-o', driver], check=True)
        for kind in ('word', 'owner'):
            out = products / kind
            out.mkdir(exist_ok=True)
            trace = client.trace(out, kind, cost=True)
            checked = subprocess.check_output([bins / 'vive', 'check', trace], text=True)
            (out / 'checked.stdout').write_text(checked)
            unit = subprocess.check_output([bins / 'nativeC', 'export', trace, 'filter_cost', ROOT_SYMBOL], text=True)
            name = subprocess.check_output([lake, 'env', 'lean', '--run', source / WORKER,
                                            trace, 'filter_cost', 'filter_region'], cwd=core, text=True).strip()
            original = out / 'pristine.c'
            original.write_text(unit)
            unit, uses = re.subn(r'\b' + name + r'\(', MARKER + '(', unit)
            unit, forms = re.subn(r'static inline (bool|int) ' + MARKER + r'\(',
                                  r'__attribute__((noinline)) \1 ' + MARKER + '(', unit)
            if uses < 3 or forms != 2:
                raise ValueError(f'{kind} marker has {uses} uses and {forms} definitions/declarations')
            outlined = out / 'outlined.c'
            outlined.write_text(unit)
            c_flags = ['-std=c11', '-I', core / 'runtime']
            cxx_flags = ['-std=c++20', '-stdlib=libstdc++'] + (['-DOWNED'] if kind == 'owner' else [])
            for role, src, cc, opts in [('pristine', original, CC, c_flags), ('vive', outlined, CC, c_flags),
                                        ('clang', source / BENCH / 'cost.cpp', CXX, cxx_flags)]:
                obj = out / (role + '.o')
                subprocess.run([cc, *FLAGS, *opts, '-c', src, '-o', obj], check=True)
                subprocess.run([cc, obj, driver, '-pthread', '-ldl', '-lm', '-o', out / role], check=True)
        (products / 'ready').touch()
        return core, source, products


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--repo', default=ROOT, type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--stage-only', action='store_true')
    args = parser.parse_args()
    if args.stage_only:
        stage(args.cache.resolve(), args.repo)
    else:
        prepare(args.cache.resolve(), args.repo, args.lake)
