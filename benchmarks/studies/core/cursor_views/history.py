"""Regrade original cursor child tapes with the published lifecycle model and ratio writer."""
import gzip
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory

from benchmarks.studies import clock_records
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
    root = products.controls(args)
    model = products.model(root)
    counts = clock_records.grade(tape, lambda _kind, size, mode: model(size, mode)[0])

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
                source=tape['environment']['source'], **counts,
                matched_published_rows=counts['cases'] * len(tables),
                tables=list(tables.values()))
