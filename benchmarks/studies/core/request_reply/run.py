#!/usr/bin/env python3
"""Issue two checked reply procedures and measure their real combined pthread executable."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, source_cache
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core
from benchmarks.studies.core.resources.issuer import elf
from benchmarks.studies.core.request_reply import link_map

C82 = '224169b907dbce076cf9795de34240feb191de7a'
OPEN = 'eac1f67661fb9ced34029c3f19a70255557f5d72'
LIBRARY = 'fc925124d3f4053b93698cbf3b13cfb5ca8783f5'
PINS = {'c82': C82, 'open': OPEN, 'before': 'b5df8260c', 'after': 'c6014b6e7'}
ENTRIES = [('paired', 'paired'), ('query', 'roundtrip')]
MODES = {'speed': ['-O3'], 'size': ['-Oz', '-flto']}
JOBS = [('11', '0', '0 22 22 1 11 22'),
        ('18446744073709551615', '1', '1 22 0 0 0 0')]


def inputs(repo, cache, role):
    form = 'open' if role == 'open' else 'bound'
    storage = 'unified' if role == 'after' else 'storage'
    name = f'library-{form}-{storage}'
    patch = HERE / 'history/reply-library.patch'
    target = source_cache(cache, name, [(cache / name, patch)]) / name
    with issuer_lock(target):
        if target.is_dir():
            return target / 'core'
        with tempfile.TemporaryDirectory(dir=cache) as scratch:
            tree = Path(scratch) / 'source'
            tree.mkdir()
            archive(repo, C82, ['core/std', 'core/runtime'], tree)
            apply_patch(tree, patch)
            if role != 'open':
                library = tree / 'core/std/reply.vive'
                library.write_text(library.read_text().replace('method nofault compute_reply', 'method compute_reply'))
            if role == 'after':
                for path in tree.rglob('*.vive'):
                    source = path.read_text()
                    if 'import storage\n' in source:
                        path.write_text(source.replace('import storage\n', ''))
            tree.rename(target)
    return target / 'core'


def compiler(args, role, cache):
    supplied = {'c82': args.c82_core, 'open': args.open_core, 'before': args.before_core, 'after': args.core}
    pin = OPEN if role == 'open' else subprocess.check_output(
        ['git', '-C', args.repo, 'rev-parse', PINS[role]], text=True).strip()
    if supplied[role]:
        core = supplied[role].resolve()
    elif role == 'open':
        core = prepare_core(args.repo, cache, OPEN, base=C82, patch=HERE / 'history/open-methods.patch')
    else:
        core = prepare_core(args.repo, cache, pin)
    binary = {'c82': args.c82_native_c, 'open': args.open_native_c}.get(role) or core / '.lake/build/bin/nativeC'
    binary = binary.resolve()
    if not binary.is_file():
        with issuer_lock(core.parent / 'native-build'):
            if not binary.is_file():
                subprocess.run([args.lake, 'build', 'nativeC'], cwd=core, check=True)
    return pin, core, binary


def run_arm(args, role, cache, out):
    pin, core, native = compiler(args, role, cache)
    library = inputs(args.repo, cache, role)
    procedures = library / 'bench/concurrency/request-reply'
    channel = library / 'std/owned_channel.vive'
    folder = out / role
    folder.mkdir(exist_ok=True)
    units = []
    generated = {}
    for name, procedure in ENTRIES:
        unit = folder / (name + '.c')
        with unit.open('wb') as output:
            subprocess.run([native, 'export', procedures / (name + '.vive'), procedure, 'vive_' + procedure,
                            '--trust-foreign-module', channel], stdout=output, check=True,
                           env={**os.environ, 'VIVE_STDLIB': str(library / 'std')})
        generated[name] = unit.stat().st_size
        units.append(unit)
    rows = {}
    for name, flags in MODES.items():
        if args.check_only and name == 'size':
            continue
        app = folder / name
        subprocess.run([args.cc, '-std=c11', '-pthread', *flags, '-ffunction-sections', '-fdata-sections',
                        '-Wl,--gc-sections', '-Wl,--strip-all', '-I', core / 'runtime',
                        *units, HERE / 'client.c', library / 'runtime/owned_channel.c', '-o', app], check=True)
        observed = []
        for seed, flag, expected in JOBS:
            actual = subprocess.check_output([app, seed, flag], text=True).strip()
            if actual != expected:
                raise ValueError(f'{role} {name} returned {actual!r} for {seed}/{flag}')
            observed.append(actual)
        rows[name] = {'elf': elf(app), 'outcomes': observed}
    return {'compiler_revision': pin, 'source_policy': 'open nofault method' if role == 'open' else 'concretely bound method',
            'nativeC': elf(native), 'generated_C_bytes': generated, 'products': rows}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=ROOT)
    ap.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_BENCH_CACHE', '/tmp/vive-bench-cache')))
    ap.add_argument('--c82-core', type=Path)
    ap.add_argument('--open-core', type=Path)
    ap.add_argument('--c82-native-c', type=Path)
    ap.add_argument('--open-native-c', type=Path)
    ap.add_argument('--before-core', type=Path)
    ap.add_argument('--core', type=Path)
    ap.add_argument('--unification', action='store_true', help='also restore and compare both unification issuers')
    ap.add_argument('--cc', default='clang-18')
    ap.add_argument('--lake', default='lake')
    ap.add_argument('--explain-size', action='store_true', help='cross the paired/query units under both compilers and retain link maps')
    ap.add_argument('--check-only', action='store_true', help='run the successful and refused real pthread controls in the speed product')
    ap.add_argument('--report', type=Path)
    ap.add_argument('--artifacts', type=Path)
    args = ap.parse_args()
    cache = args.cache.resolve() / 'request-reply'
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='vive-request-reply-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        roles = ['c82', 'open']
        if args.unification or args.before_core or args.core or args.explain_size:
            roles += ['before', 'after']
        results = {role: run_arm(args, role, cache, out) for role in roles}
        equality = {}
        for left, right in [('c82', 'open'), ('before', 'after')]:
            if right not in results:
                continue
            equality[left + '/' + right] = {name: filecmp.cmp(out / left / name, out / right / name, shallow=False)
                                          for name in ['paired.c', 'query.c', *results[left]['products']]}
        data = {'study': 'core-request-reply-products', 'library_revision': LIBRARY,
                'target': subprocess.check_output([args.cc, '-dumpmachine'], text=True).strip(),
                'clang': subprocess.check_output([args.cc, '--version'], text=True).splitlines()[0],
                'arms': results, 'byte_identical': equality}
        if args.explain_size:
            cores = {role: compiler(args, role, cache)[1] for role in ('before', 'after')}
            modes = {'speed': MODES['speed']} if args.check_only else MODES
            provider = inputs(args.repo, cache, 'c82') / 'runtime/owned_channel.c'
            data['crossed_units'] = link_map.measure(out, cores, provider, HERE / 'client.c', args.cc, modes, JOBS)
        encoded = json.dumps(data, indent=2) + '\n'
        if args.report:
            args.report.write_text(encoded)
        else:
            print(encoded, end='')


if __name__ == '__main__':
    main()
