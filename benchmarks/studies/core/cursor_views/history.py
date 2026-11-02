"""Regrade original cursor child tapes with the published lifecycle model and ratio writer."""
from collections import Counter
import gzip
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

from benchmarks.studies.core.cursor_views import products


TABLES = {
    'vive-rust': ('first_tables', {'rust': 'ratios.tsv'}),
    'vive-rust-cpp': ('cpp_tables', {'rust': 'fd05-vive-rust.tsv', 'cpp': 'fd05-vive-cpp.tsv'}),
}


def read_tape(path, profile):
    if path.is_file():
        return json.loads(gzip.decompress(path.read_bytes()))['original'][profile]['tape']
    return {
        'protocol': json.loads((path / 'cursor-protocol.json').read_text()),
        'environment': json.loads((path / 'environment.json').read_text()),
        'samples': list(map(json.loads, (path / 'cursor-samples.jsonl').read_text().splitlines())),
        'groups': list(map(json.loads, (path / 'cursor-groups.jsonl').read_text().splitlines())),
    }


def grade(args, profile, out):
    tape = read_tape(args.grade_tape, profile)
    protocol, groups = tape['protocol'], tape['groups']
    samples = {row['pid']: row for row in tape['samples']}
    root = products.controls(args)
    model = products.model(root)
    for row in samples.values():
        _, size, mode, _ = row['case']
        digest, elapsed = map(int, row['stdout'].split())
        expected = (model(size, mode)[0] * row['repeats']) % (1 << 64)
        if (digest, elapsed, row['status'], row['stderr']) != (expected, row['elapsed_ns'], 0, ''):
            raise ValueError(f"Child {row['pid']} differs from the original returned-word and clock witness")

    selected = Counter()
    for group in groups:
        children = [samples[pid] for pid in group['pids']]
        expected_order = protocol['orders'][group['block']]
        observed_order = [row['arm'] for row in children]
        same_group = all(row['case'] == group['case'] and row['block'] == group['block'] for row in children)
        if not same_group or observed_order != expected_order or observed_order != group['order']:
            raise ValueError(f"Child order differs for {group['case']} block {group['block']}")
        quiet = all(row['sibling_ticks'] == 0 and row['cpu_wall'] >= 0.98 for row in children)
        if quiet != group['accepted']:
            raise ValueError(f"Recorded admission differs for {group['case']} block {group['block']}")
        if quiet:
            selected[tuple(group['case']), group['block']] += 1
    schedule = {(tuple(case), block) for case in protocol['cases'] for block in range(len(protocol['orders']))}
    if set(selected) != schedule or any(count != 1 for count in selected.values()):
        raise ValueError('The accepted groups do not cover the original schedule exactly once')

    write_ratios = runpy.run_path(str(root / 'core/bench/owned-vector/paired_lifecycle.py'))['write_ratios']
    publication, tables = TABLES[profile]
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out) as scratch:
        stage = Path(scratch)
        for key in ('samples', 'groups'):
            (stage / f'cursor-{key}.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in tape[key]))
        for baseline, filename in tables.items():
            write_ratios(stage, 'cursor', baseline)
            generated = 'cursor-ratios.tsv' if baseline == 'rust' else 'cursor-cpp-ratios.tsv'
            source = str(products.FIXTURE / 'results' / filename)
            published = products.command(['git', '-C', args.repo, 'show', products.PINS[publication] + ':' + source])
            if (stage / generated).read_text() != published:
                raise ValueError(f'Regraded {filename} differs from the published ratios')
            (stage / generated).replace(out / filename)
    return dict(study=args.study, historical_profile=profile, observer='archived child tapes',
                source=tape['environment']['source'],
                cases=len(protocol['cases']), orders=protocol['orders'], seed=protocol['seed'],
                target_ms=protocol['target_ms'], children=len(samples),
                pilots=sum(row['phase'] == 'pilot' for row in samples.values()),
                attempted_groups=len(groups), admitted_groups=len(selected),
                matched_published_rows=len(protocol['cases']) * len(tables),
                tables=list(tables.values()))
