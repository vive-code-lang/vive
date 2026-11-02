"""Issue the three recorded deque growth strategies and run their original four-arm clock."""
import argparse
import gzip
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from clock import grade, json_lines
from prepare import arguments, operator
from wrap_products import LAYOUTS, existing_products, link_driver
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core, restore_program

SOURCES = json.loads((HERE / 'growth-sources.json').read_text())
ROLES = ('preserve', 'full', 'spare', 'rust')
KINDS = {'existing': ('wrap_words', 'wrap_owners'), 'transfer': ('ring_word', 'ring_owner')}
QUICK = {'existing': ('wrap_words', 4096, 0), 'transfer': ('ring_word', 4096, 8)}
ORIGINAL_LINKS = {arm: (arm, 'vive') for arm in ROLES[:-1]} | {'rust': ('preserve', 'rust')}
FROZEN = {'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
          'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
CONTROL_GEOMETRIES = {'existing': (QUICK['existing'], ('wrap_owners', 4096, 3)),
                      'transfer': (QUICK['transfer'], ('ring_owner', 4096, 3))}
FROZEN_LINKS = {'before': ('before', 'vive'), 'after': ('after', 'vive'),
                'cpp': ('cpp', 'cpp'), 'rust': ('preserve', 'rust')}


def restore(repo, cache):
    sources = cache / 'growth-sources'
    with issuer_lock(sources):
        if not sources.is_dir():
            with tempfile.TemporaryDirectory(dir=sources.parent) as scratch:
                staged = Path(scratch) / 'sources'
                selected = staged / 'preserve'
                selected.mkdir(parents=True)
                archive(repo, SOURCES['public'], SOURCES['files'], selected)
                apply_patch(selected, HERE / 'staged-source-label.patch')
                for role in ROLES[:-1]:
                    tree = staged / role
                    if role != 'preserve':
                        shutil.copytree(selected, tree)
                        apply_patch(tree, tree / f'core/bench/deque-transfer/policies/{role}.patch')
                    (tree / 'source-revision').write_text(SOURCES['roles'][role] + '\n')
                staged.rename(sources)
    return sources


def issue(args, sources, family):
    products = args.cache / 'growth-products' / family
    with issuer_lock(products):
        if products.is_dir():
            return products
        compiler = prepare_core(args.repo, args.issuers or args.cache, SOURCES['issuer'])
        native = compiler / '.lake/build/bin/nativeC'
        with issuer_lock(native):
            if not native.is_file():
                subprocess.run([args.lake, 'build', 'nativeC'], cwd=compiler, check=True)
        os.environ.update(CC=args.cc, RUSTC=args.rustc)
        with tempfile.TemporaryDirectory(dir=products.parent) as scratch:
            staged = Path(scratch) / 'products'
            staged.mkdir()
            for role in ROLES[:-1]:
                tree, out = sources / role, staged / role
                out.mkdir()
                if family == 'existing':
                    existing_products(out, tree, compiler, args.cc, args.rustc, staged / 'rust.a')
                    continue
                core = tree / 'core'
                for link, target in [(core / '.lake/build/bin/nativeC', native),
                                     (core / 'runtime', compiler / 'runtime')]:
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if not link.exists():
                        link.symlink_to(target)
                source, lifecycle = operator(tree)
                lifecycle.build(out, source.HERE, {'ring_word': False, 'ring_owner': True})
            staged.rename(products)
    return products


def frozen_products(args, sources, original, family):
    products = args.cache / 'growth-frozen' / family
    with issuer_lock(products):
        if products.is_dir():
            return products
        with tempfile.TemporaryDirectory(dir=products.parent) as scratch:
            staged = Path(scratch) / 'products'
            staged.mkdir()
            (staged / 'preserve').symlink_to(original / 'preserve', target_is_directory=True)
            base = sources / 'preserve' / 'core'
            driver = base / 'bench/owned-vector/driver.c'
            cflags = ['-O3', '-std=c11', '-march=x86-64-v3']
            for arm, revision in FROZEN.items():
                supplied = getattr(args, arm + '_core')
                core = supplied or prepare_core(args.repo, args.issuers or args.cache, revision)
                if supplied:
                    stamp = core.parent / 'revision'
                    actual = (stamp.read_text().strip() if stamp.is_file() else
                              subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip())
                    if actual != revision:
                        raise ValueError(f'{arm} Core has revision {actual}, expected {revision}')
                native = core / '.lake/build/bin/nativeC'
                with issuer_lock(native):
                    if not native.is_file():
                        subprocess.run([args.lake, 'build', 'nativeC'], cwd=core, check=True)
                out = staged / arm
                out.mkdir()
                for kind in KINDS[family]:
                    relative = (f'core/bench/deque-gap/{kind}.vive' if family == 'existing'
                                else 'core/bench/deque-transfer/workload.vive')
                    proc = kind + '_run' if family == 'existing' else kind
                    entry = restore_program(args.repo, SOURCES['public'], relative, out / 'source', unified=arm == 'after')
                    symbol = 'vive_' + kind
                    unit, obj = out / (kind + '.c'), out / (kind + '.o')
                    unit.write_bytes(subprocess.check_output([native, 'export', entry, proc, symbol]))
                    subprocess.run([args.cc, *cflags, '-I', core / 'runtime', '-DVIVE_OBSERVE=0',
                                    '-c', unit, '-o', obj], check=True)
                    link_driver(args.cc, cflags, driver, out, kind, 'vive', symbol, obj)
            out = staged / 'cpp'
            out.mkdir()
            source = base / 'bench/deque-gap/controls.cpp' if family == 'existing' else HERE / 'growth-transfer-control.cpp'
            obj = out / 'controls.o'
            subprocess.run([args.cxx, '-O3', '-std=c++20', '-march=x86-64-v3',
                            '-c', source, '-o', obj], check=True)
            for kind in KINDS[family]:
                link_driver(args.cc, cflags, driver, out, kind, 'cpp', 'run_' + kind, obj, linker=args.cxx)
            staged.rename(products)
    return products


def prepare_clients(products, destination, family, links):
    for kind in KINDS[family]:
        for layout in LAYOUTS:
            for arm, (provider, language) in links.items():
                (destination / f'{kind}-{arm}-{layout}').symlink_to(products / provider / f'{kind}-{language}-{layout}')


def qualifications(products, family, digest, links):
    checks = 0
    modes = range(4 if family == 'existing' else 10)
    with tempfile.TemporaryDirectory() as scratch:
        target = Path(scratch)
        prepare_clients(products, target, family, links)
        for exe in sorted(target.iterdir()):
            kind = exe.name.split('-')[0]
            for n in (0, 1, 4, 17, 4096, 65536):
                for mode in modes:
                    value, elapsed = map(int, subprocess.check_output([exe, str(n), str(mode), '1']).split())
                    if value != digest(kind, n, mode) or elapsed < 1:
                        raise ValueError(f'{exe.name} {n} {mode}: unexpected public result')
                    checks += 1
    return checks


def decisions(directory, lifecycle, plan):
    from statistics import quantiles
    samples = {r['pid']: r for r in json_lines(directory / 'strategies-samples.jsonl')}
    groups = {}
    for g in json_lines(directory / 'strategies-groups.jsonl'):
        if g['accepted']:
            members = [samples[pid] for pid in g['pids']]
            groups.setdefault(tuple(g['case']), []).append({r['arm']: r['elapsed_ns'] / r['repeats'] for r in members})
    selections = {}
    for arm in ('full', 'spare'):
        lifecycle.strategy_ratios(directory, 'preserve', arm)
        (directory / 'strategies-ratios.tsv').replace(directory / f'{arm}-ratios.tsv')
        grouped = []
        for kind, n, mode in dict.fromkeys(tuple(case[:3]) for case in plan['cases']):
            key = kind, n, mode
            cuts = [quantiles([row[arm] / row['preserve'] for row in groups[*key, layout]],
                              n=4, method='inclusive') for layout in LAYOUTS]
            faster = all(median <= 0.95 and hi < 1 for _, median, hi in cuts)
            slower = all(median >= 1.05 and lo > 1 for lo, median, _ in cuts)
            grouped.append({'kind': kind, 'n': n, 'mode': mode, 'driver_first': cuts[0],
                            'kernel_first': cuts[1], 'material': 'faster' if faster else 'slower' if slower else 'neither'})
        selections[arm] = grouped
        (directory / f'{arm}-selection.json').write_text(json.dumps(grouped, indent=2) + '\n')
    return selections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=KINDS)
    arguments(parser)
    parser.add_argument('--profile', choices=('quick', 'original', 'recorded', 'qualify', 'controls', 'controls-qualify', 'histories', 'attribution', 'placement'), default='quick')
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--before-core', type=Path, help='Prebuilt Core at the frozen before revision')
    parser.add_argument('--after-core', type=Path, help='Prebuilt Core at the frozen after revision')
    parser.add_argument('--cxx', default='clang++-18')
    parser.add_argument('--seed', type=int, help='Alternate balanced order for the frozen controls')
    parser.add_argument('--target-ms', type=int, help='Override the native clock calibration interval')
    parser.add_argument('--original', type=Path, help='Original uncompressed producer directory')
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if args.profile != 'recorded' and args.cpu is None:
        args.cpu = min(os.sched_getaffinity(0))
    args.cache, args.repo = args.cache.resolve(), args.repo.resolve()
    sources = restore(args.repo, args.cache)
    source, lifecycle = operator(sources / 'preserve')
    if args.family == 'existing':
        digest = importlib.import_module('bench.deque-gap.measure').digest
    else:
        def digest(kind, n, mode):
            return source.model(n, mode)[0]
    original = args.original or HERE / 'original' / ('growth-' + args.family)
    def read(name):
        path = original / name
        return path.read_bytes() if path.exists() else gzip.decompress((original / (name + '.gz')).read_bytes())
    plan = json.loads(read('strategies-protocol.json'))
    out = (args.artifacts or Path(tempfile.mkdtemp(prefix='vive-deque-growth-'))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.profile == 'histories':
        from growth_histories import observe
        observe(args, sources, SOURCES, out)
        return
    if args.profile == 'placement':
        if args.family != 'transfer':
            parser.error('placement uses the transfer reserve-and-fill client')
        from growth_profiles import placement
        original_products = issue(args, sources, args.family)
        frozen = frozen_products(args, sources, original_products, args.family)
        placement(args, sources / 'preserve', frozen, FROZEN['after'], lifecycle, digest, out)
        return
    if args.profile == 'attribution':
        from growth_profiles import observe
        original_products = issue(args, sources, args.family)
        frozen = frozen_products(args, sources, original_products, args.family)
        observe(args, sources, original_products, frozen, CONTROL_GEOMETRIES[args.family], digest, out)
        return
    controls = args.profile.startswith('controls')
    links = FROZEN_LINKS if controls else ORIGINAL_LINKS
    if args.profile == 'recorded':
        for name in ('strategies-samples.jsonl', 'strategies-groups.jsonl', 'strategies-protocol.json'):
            (out / name).write_bytes(read(name))
    else:
        products = issue(args, sources, args.family)
        if controls:
            products = frozen_products(args, sources, products, args.family)
        verification = products / 'qualification.json'
        with issuer_lock(verification):
            if args.profile in ('qualify', 'controls-qualify') or not verification.is_file():
                checked = qualifications(products, args.family, digest, links)
                pending = verification.with_suffix('.partial')
                pending.write_text(json.dumps({'complete_native_results': checked}) + '\n')
                pending.replace(verification)
        if args.profile in ('qualify', 'controls-qualify'):
            shutil.copyfile(verification, out / 'report.json')
            return
        prepare_clients(products, out, args.family, links)
        geometries = CONTROL_GEOMETRIES[args.family] if controls else (QUICK[args.family],)
        cells = ([tuple(case) for case in plan['cases']] if args.profile == 'original'
                 else [(*geometry, layout) for geometry in geometries for layout in LAYOUTS])
        target = args.target_ms or (plan['target_ms'] if args.profile == 'original' else 20)
        lifecycle.measure(out, args.cpu, cells, digest, target, modes=dict.fromkeys(links, 0),
                          seed=args.seed if controls and args.seed is not None else plan['seed'], name='strategies')
    measured = json.loads((out / 'strategies-protocol.json').read_text())
    result = grade(out, 'strategies', digest)
    if controls:
        for baseline in ('before', 'cpp'):
            lifecycle.strategy_ratios(out, baseline, 'after')
            (out / 'strategies-ratios.tsv').replace(out / f'after-{baseline}-ratios.tsv')
        selections = {}
    else:
        selections = decisions(out, lifecycle, measured)
    if args.profile == 'recorded':
        for arm in selections:
            if (out / f'{arm}-ratios.tsv').read_bytes() != read(f'{arm}-ratios.tsv'):
                raise ValueError(f'{arm} paired ratios differ from the recorded table')
            if selections[arm] != json.loads(read(f'{arm}-selection.json')):
                raise ValueError(f'{arm} material decisions differ from the recorded table')
    result.update(profile=args.profile, roles=list(links), sources=FROZEN if controls else SOURCES['roles'], seed=measured['seed'],
                  selections=selections)
    (out / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
    print(f'{args.family}: {result["physical_children"]} children, {result["admitted_groups"]} admitted groups')


if __name__ == '__main__':
    main()
