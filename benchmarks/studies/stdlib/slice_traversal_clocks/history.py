"""Recompute the recorded slice comparison tables and two-placement owner decisions."""
import csv
import gzip
import io
import json
from pathlib import Path
import statistics
import subprocess
from tempfile import TemporaryDirectory

from benchmarks.studies import clock_records
from benchmarks.studies.stdlib.slice_traversal_clocks import operators

HISTORY = operators.HERE / 'history.json.gz'


def read():
    return json.loads(gzip.decompress(HISTORY.read_bytes()))


def rates(tape, selected):
    samples = {r['pid']: r for r in tape['samples']}
    cells = {}
    for group in selected:
        values = {samples[pid]['arm']: samples[pid]['elapsed_ns'] / samples[pid]['repeats'] for pid in group['pids']}
        cells.setdefault(tuple(group['case']), []).append(values)
    return cells


def selection(tape, accepted):
    cells = rates(tape, accepted)
    result = []
    for kind, size, mode in dict.fromkeys(tuple(case[:3]) for case in tape['protocol']['cases']):
        quartiles = []
        for layout in ('clock-first', 'kernel-first'):
            ratios = [r['fast'] / r['old'] for r in cells[kind, size, mode, layout]]
            quartiles.append(statistics.quantiles(ratios, n=4, method='inclusive'))
        faster = all(q[1] <= .95 and q[2] < 1 for q in quartiles)
        slower = all(q[1] >= 1.05 and q[0] > 1 for q in quartiles)
        result.append(dict(kind=kind, n=size, mode=mode, driver_first=quartiles[0], kernel_first=quartiles[1],
                           material='faster' if faster else 'slower' if slower else 'neither'))
    return result


def grade(panel, record, expected, writer, repo):
    tape = record['tape'].copy()
    for key, source in record.get('git_tapes', {}).items():
        data = subprocess.check_output(['git', '-C', repo, 'show', source])
        tape[key] = list(map(json.loads, gzip.decompress(data).splitlines()))
    result = clock_records.grade(tape, lambda _kind, size, mode: expected(size, mode))
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        for name in ('groups', 'samples'):
            (directory / f'{panel.tape}-{name}.jsonl').write_text(''.join(json.dumps(r) + '\n' for r in tape[name]))
        if panel is operators.OWNER_ORDER:
            writer(directory)
            table = list(csv.DictReader((directory / 'elapsed.tsv').read_text().splitlines(), delimiter='\t'))
            recorded = []
            for body in record['tables'].values():
                recorded.extend(csv.DictReader(io.StringIO(body), delimiter='\t'))
            key = lambda r: (r['kind'], r['n'], r['mode'], r['layout'], r['arm'], r['relative_to'])
            if sorted(table, key=key) != sorted(recorded, key=key):
                raise ValueError('Owner-order elapsed tables differ from their archived rows')
            decisions = selection(tape, [r for r in tape['groups'] if r['accepted']])
            if decisions != record['selection']:
                raise ValueError('Two-placement owner-order decisions differ from the archived selection')
            result['selection'] = decisions
            result['matched_rows'] = len(table)
        else:
            writer(directory, panel.tape)
            actual = (directory / (panel.tape + '-ratios.tsv')).read_text()
            if actual != next(iter(record['tables'].values())):
                raise ValueError('The original paired-ratio table differs from its child observations')
            result['matched_rows'] = result['cases']
    return dict(observer='archived child tapes', source=record['source'], **result)
