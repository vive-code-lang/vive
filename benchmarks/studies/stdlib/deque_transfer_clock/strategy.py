"""Reissue the three historical masked, growth and reserve clock comparisons."""
import argparse
from collections import defaultdict
import gzip
import importlib.util
import json
import math
import os
from pathlib import Path
from statistics import quantiles
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from clock import grade, json_lines
from wrap_products import existing_products
from prepare import arguments, operator
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

PROVIDERS = json.loads((HERE / 'strategy-sources.json').read_text())
SCOPES = {r['name']: r for r in json.loads((HERE / 'original-scopes.json').read_text())}
CASES = {'masked-chunks': ('policy-clock', 'masked', 'chunks', 'ring_word', 4),
         'legacy-growth': ('growth-clock', 'public', 'updated', 'wrap_words', 0),
         'split-reserve': ('reserve-qualified-clock', 'public', 'split_path', 'ring_word', 8)}
REPORTER = '133958442006b77beca2ea52657c76e18128de30'
REPORT_FILES = ['core/bench/algorithms/measure.py', 'core/bench/btree-into/sample_clear.py',
                'core/bench/owned-vector/paired_lifecycle.py', 'core/bench/deque-transfer/measure.py',
                'core/bench/deque-gap/measure.py', 'core/bench/lifecycles.py', 'core/bench/owned-collections/oracle.py']


def source_tree(repo, cache, revision):
    target = cache / 'strategy-sources' / revision
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                tree = Path(tmp) / 'tree'
                tree.mkdir()
                if revision == REPORTER:
                    archive(repo, revision, REPORT_FILES, tree)
                else:
                    provider = PROVIDERS[revision]
                    for role in provider['roles']:
                        archive(repo, role['revision'], role['files'], tree)
                    if provider.get('provider_patch'):
                        apply_patch(tree, HERE / provider['provider_patch'])
                if revision == REPORTER:
                    apply_patch(tree, HERE / 'staged-source-label.patch')
                (tree / 'source-revision').write_text(revision + '\n')
                tree.rename(target)
    return target


def observers(tree, legacy):
    ring, lifecycle = operator(tree)
    if not legacy:
        return lambda kind, n, mode: ring.model(n, mode)[0], lifecycle
    spec = importlib.util.spec_from_file_location('historical_wrapped_deque', tree / 'core/bench/deque-gap/measure.py')
    wrapped = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(wrapped)
    return wrapped.digest, lifecycle


def products(args, revision, legacy, lifecycle):
    recipe = PROVIDERS[revision]
    cache, repo = args.cache.resolve(), args.repo.resolve()
    target = cache / 'strategy-products' / revision / ('wrap' if legacy else 'transfer')
    with issuer_lock(target):
        if not target.is_dir():
            tree = source_tree(repo, cache, revision)
            issuer = prepare_core(repo, (args.issuers or cache).resolve(), recipe['issuer'])
            native = issuer / '.lake/build/bin/nativeC'
            with issuer_lock(native):
                if not native.is_file():
                    subprocess.run([args.lake, 'build', 'nativeC'], cwd=issuer, check=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                output = Path(tmp) / 'products'
                output.mkdir()
                if legacy:
                    existing_products(output, tree, issuer, args.cc, args.rustc, output / 'stock.a')
                else:
                    core = tree / 'core'
                    for name, location in (('.lake/build/bin/nativeC', native), ('runtime', issuer / 'runtime')):
                        link = core / name
                        link.parent.mkdir(parents=True, exist_ok=True)
                        if not link.exists():
                            link.symlink_to(location)
                    lifecycle.CORE = core
                    lifecycle.CLOCK = core / 'bench/owned-vector'
                    os.environ.update(CC=args.cc, RUSTC=args.rustc)
                    environment = lifecycle.build(output, core / 'bench/deque-transfer', ('ring_word', 'ring_owner'))
                    (output / 'environment.json').write_text(json.dumps(environment, indent=2) + '\n')
                output.rename(target)
    return target


def selections(directory, plan, baseline, candidate):
    samples = {r['pid']: r for r in json_lines(directory / 'strategies-samples.jsonl')}
    groups = defaultdict(list)
    for group in json_lines(directory / 'strategies-groups.jsonl'):
        if group['accepted']:
            pair = {samples[pid]['arm']: samples[pid] for pid in group['pids']}
            a, b = pair[candidate], pair[baseline]
            groups[tuple(group['case'])].append((a['elapsed_ns'] / a['repeats']) / (b['elapsed_ns'] / b['repeats']))
    result = []
    for kind, n, mode in dict.fromkeys(tuple(case[:3]) for case in plan['cases']):
        cuts = [quantiles(groups[kind, n, mode, layout], n=4, method='inclusive')
                for layout in ('clock-first', 'kernel-first')]
        faster = all(q[1] <= 0.95 and q[2] < 1 for q in cuts)
        slower = all(q[1] >= 1.05 and q[0] > 1 for q in cuts)
        result.append({'kind': kind, 'n': n, 'mode': mode, 'driver_first': cuts[0], 'kernel_first': cuts[1],
                       'material': 'faster' if faster else 'slower' if slower else 'neither'})
    return result


def compare(directory, scope, baseline, candidate, digest, lifecycle):
    summary = grade(directory, 'strategies', digest)
    plan = json.loads((directory / 'strategies-protocol.json').read_text())
    lifecycle.strategy_ratios(directory, baseline, candidate)
    decisions = selections(directory, plan, baseline, candidate)
    (directory / 'selection.json').write_text(json.dumps(decisions, indent=2) + '\n')
    summary.update(cohort=scope['name'], ratio_rows=len((directory / 'strategies-ratios.tsv').read_text().splitlines()) - 1,
                   selections=len(decisions))
    return summary, decisions


def history(scope, baseline, candidate, digest, lifecycle):
    original = HERE / scope['original']
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for file in ('strategies-samples.jsonl', 'strategies-groups.jsonl', 'strategies-protocol.json'):
            (out / file).write_bytes(gzip.decompress((original / (file + '.gz')).read_bytes()))
        summary, decisions = compare(out, scope, baseline, candidate, digest, lifecycle)
        if (out / 'strategies-ratios.tsv').read_bytes() != gzip.decompress((original / 'strategies-ratios.tsv.gz').read_bytes()):
            raise ValueError('original paired ratios differ from their source reporter')
        expected = json.loads(gzip.decompress((original / 'selection.json.gz').read_bytes()))
        for actual, reference in zip(decisions, expected, strict=True):
            if any(actual[k] != reference[k] for k in ('kind', 'n', 'mode', 'material')) or any(
                    not math.isclose(x, y, rel_tol=1e-14) for k in ('driver_first', 'kernel_first')
                    for x, y in zip(actual[k], reference[k], strict=True)):
                raise ValueError(f'original two-layout selection differs for {actual["kind"]}/{actual["mode"]}')
        return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('strategy', choices=CASES)
    arguments(parser)
    parser.add_argument('--profile', choices=('quick', 'original'), default='quick')
    parser.add_argument('--source-only', action='store_true')
    parser.add_argument('--history-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--target-ms', type=int)
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    cohort, baseline, candidate, kind, mode = CASES[args.strategy]
    scope = SCOPES[cohort]
    legacy = args.strategy == 'legacy-growth'
    repo, cache = args.repo.resolve(), args.cache.resolve()
    reporting = source_tree(repo, cache, REPORTER)
    revisions = {role: scope['source_roles'][role] for role in (baseline, candidate)}
    if args.source_only:
        for revision in revisions.values():
            print(source_tree(repo, cache, revision))
        return
    digest, lifecycle = observers(reporting, legacy)
    if args.history_only:
        print(json.dumps(history(scope, baseline, candidate, digest, lifecycle)))
        return
    actors = {role: products(args, revision, legacy, lifecycle) for role, revision in revisions.items()}
    actors['rust'] = actors[baseline]
    if args.prepare_only:
        print(json.dumps({role: str(path) for role, path in actors.items()}))
        return
    plan = json.loads(gzip.decompress((HERE / scope['original'] / 'strategies-protocol.json.gz').read_bytes()))
    cases = [tuple(c) for c in plan['cases']]
    if args.profile == 'quick':
        cases = [c for c in cases if c[:3] == (kind, 4096, mode)]
    target_ms = args.target_ms or (scope['target_ms'] if args.profile == 'original' else 35)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as tmp:
        out = (args.artifacts or Path(tmp)).resolve()
        out.mkdir(parents=True, exist_ok=True)
        for workload, _, _, layout in cases:
            for arm, folder in actors.items():
                alias = out / f'{workload}-{arm}-{layout}'
                if not alias.is_file():
                    alias.symlink_to(folder / f'{workload}-{"rust" if arm == "rust" else "vive"}-{layout}')
        lifecycle.measure(out, cpu, cases, digest, target_ms, modes=plan['modes'], seed=scope['seed'], name='strategies')
        summary, _ = compare(out, scope, baseline, candidate, digest, lifecycle)
        summary.update(profile=args.profile, cpu=cpu, source_roles=scope['source_roles'])
        (out / 'report.json').write_text(json.dumps(summary, indent=2) + '\n')
        print(json.dumps(summary))


if __name__ == '__main__':
    main()
