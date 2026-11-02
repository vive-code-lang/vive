"""Count the original HashMap filter call and full exported lifecycle separately."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import cache
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import BENCH, HERE, ISSUER, MARKER, READER, ROOT, ROOT_SYMBOL, SOURCE, module, prepare

EARLY_SOURCE = '30a9c386ed484e6f184a3f67b67bf1cf8bfe8105'
EARLY_ISSUER = 'cea48e724c203c2e491000de69fe9cd63ecdcc62'
EARLY_FIELDS = {('word',65536,0,0): {'vive_filter_Ir':1966136,'clang_filter_Ir':655391},
                ('word',65536,0,1): {'vive_filter_Ir':4299943,'clang_filter_Ir':7199878}}
FIELDS = ('vive_filter_Ir', 'clang_filter_Ir', 'vive_whole_Ir', 'clang_whole_Ir')
MODES = ('keep', 'remove-half', 'remove-all', 'take-first', 'edit-remove-half', 'close-unread')
FULL = list(product(('word', 'owner'), (4096, 65536), (0, 1), range(6)))
BOUNDED = [('word' if mode % 2 == 0 else 'owner', 4096, (mode // 2) % 2, mode) for mode in range(6)]


@cache
def expected(n, mode):
    visited = min(n, 1) if mode == 3 else 0 if mode == 5 else n
    erased = (n + 1) // 2 if mode in (1, 4) else n if mode == 2 else visited if mode == 3 else 0
    total = sum(i + (i ^ 256) for i in range(n)) + (17 * visited if mode == 4 else 0)
    return ((((7 * 33 + visited) * 33 + erased) * 33 + total) * 33 + n - erased) % 2**64


def controls(core, products, workers):
    native = core / '.lake/build/bin/nativeC'
    shapes = list(product(('word', 'owner'), (0, 1, 7, 19, 4096, 65536), (0, 1), range(6)))
    def check(shape):
        kind, n, sparse, mode = shape
        args = list(map(str, (n, mode, sparse)))
        want = expected(n, mode)
        for role in ('pristine', 'vive', 'clang'):
            answer = int(subprocess.check_output([products / kind / role, *args], text=True))
            if answer != want:
                raise ValueError((shape, role, answer, want))
        if n <= 7:
            answer = json.loads(subprocess.check_output([native, 'reference', products / kind / 'trace.vive',
                                'filter_cost', *args, '--fuel', '6500000'], text=True))
            if answer != {'status': 'ok', 'result': want}:
                raise ValueError((shape, answer, want))
        return {'case': shape, 'result': want, 'native_roles': 3, 'reference': n <= 7}
    with ThreadPoolExecutor(workers) as pool:
        return list(pool.map(check, shapes))


def observe(products, reader, dumps, job):
    kind, n, sparse, mode, role, scope = job
    file = dumps / f'{kind}-{role}-{n}-{sparse}-{mode}-{scope}.cg'
    marker = ROOT_SYMBOL if scope == 'whole' else MARKER
    args = ['valgrind', '--tool=callgrind', '--quiet', '--collect-atstart=no',
            '--toggle-collect=' + marker, '--callgrind-out-file=' + str(file),
            products / kind / role, str(n), str(mode), str(sparse)]
    output = subprocess.check_output(args, env=os.environ | {'LD_BIND_NOW': '1'}, text=True)
    digest = int(output)
    if digest != expected(n, mode):
        raise ValueError((job, digest, expected(n, mode)))
    _, total, edges = reader.read(file, (MARKER,) if scope == 'whole' else ())
    return dict(kind=kind, n=n, sparse=sparse, mode=mode, role=role, scope=scope,
                Ir=total, edges=edges, digest=digest)


def paired(cases, records, historical):
    index = {(r['kind'], r['n'], r['sparse'], r['mode'], r['role'], r['scope']): r for r in records}
    rows = []
    for case in cases:
        kind, n, sparse, mode = case
        row = dict(kind=kind, n=n, sparse=sparse, mode=mode, operation=MODES[mode])
        for role in ('vive', 'clang'):
            whole, marked = index[case + (role, 'whole')], index[case + (role, 'filter')]
            if whole['edges'][MARKER] != marked['Ir']:
                raise ValueError((case, role, whole['edges'][MARKER], marked['Ir']))
            row[role + '_filter_Ir'] = marked['Ir']
            row[role + '_whole_Ir'] = whole['Ir']
        row['original_deltas'] = {key: row[key] - value for key, value in historical.get(case, {}).items()}
        rows.append(row)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--early', action='store_true', help='use the separately measured earlier compiler and map source')
    parser.add_argument('--full', action='store_true', help='all 48 original cells, 432 native and 72 Reference controls')
    parser.add_argument('--archive', action='store_true', help='run the original public table regrade')
    parser.add_argument('--cache', type=Path, default=Path(os.environ.get('VIVE_MAP_FILTER_IR_CACHE',
                       Path(tempfile.gettempdir()) / 'vive-map-filter-ir')))
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--jobs', type=int, default=min(8, len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else 4))
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if args.archive and args.early:
        rows = [dict(kind=kind, n=n, sparse=sparse, mode=mode, **fields)
                for (kind, n, sparse, mode), fields in EARLY_FIELDS.items()]
        print(json.dumps(dict(source=EARLY_SOURCE, issuer=EARLY_ISSUER, retained_fields=rows), indent=2))
        return
    if args.archive:
        archive = ROOT / 'benchmarks/cases/stdlib/hash/std_hash_common/replay.py'
        subprocess.run([sys.executable, '-I', '-S', archive, 'map-filter'], check=True)
        return
    issuer, provider = (EARLY_ISSUER, EARLY_SOURCE) if args.early else (ISSUER, SOURCE)
    cache_dir = args.cache.resolve() / 'earlier' if args.early else args.cache.resolve()
    core, source, products = prepare(cache_dir, args.repo, args.lake, issuer, provider)
    reader = module('map_filter_ir_reader', source / READER)
    table = ROOT / BENCH / 'results/clang-filter.tsv'
    with table.open() as f:
        historical = {(r['kind'], int(r['n']), int(r['sparse']), int(r['mode'])):
                      {k: int(r[k]) for k in FIELDS} for r in csv.DictReader(f, delimiter='\t')}
    if args.early:
        historical = EARLY_FIELDS
    cases = FULL if args.full else list(EARLY_FIELDS) if args.early else BOUNDED
    observations = controls(core, products, args.jobs) if args.full else []
    with tempfile.TemporaryDirectory(prefix='map-filter-Ir-') as tmp:
        out = args.artifacts or Path(tmp)
        dumps = out / 'profiles'
        dumps.mkdir(parents=True, exist_ok=True)
        jobs = [(*case, role, scope) for case in cases for role, scope in product(('vive', 'clang'), ('whole', 'filter'))]
        with ThreadPoolExecutor(args.jobs) as pool:
            records = list(pool.map(lambda job: observe(products, reader, dumps, job), jobs))
        rows = paired(cases, records, historical)
        summary = dict(source=provider, issuer=issuer, cells=len(rows), profiles=len(records),
                       edge_isolated_matches=len(records)//2, native_controls=len(observations)*3,
                       reference_controls=sum(x['reference'] for x in observations),
                       original_fields_available=sum(len(r['original_deltas']) for r in rows),
                       original_fields_equal=sum(v==0 for r in rows for v in r['original_deltas'].values()))
        if args.artifacts:
            (out/'report.json').write_text(json.dumps(dict(summary=summary, paired=rows, profiles=records,
                                                        controls=observations), indent=2)+'\n')
        print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
