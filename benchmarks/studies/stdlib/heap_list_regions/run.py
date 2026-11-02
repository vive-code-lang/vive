"""Count instructions in the original owning heap or linked-list client."""
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import PANELS, arguments, prepare

ORIGINAL = json.loads(gzip.decompress((HERE / 'original.json.gz').read_bytes()))
QUICK = {'heap': (('heap-original', 'heap-combined'), 'mixed'),
         'list': (('list-selected', 'list-opened'), '255-1-1')}


def shape(family, row):
    if family == 'heap':
        return row['case'], row['inputs'], row['frame']
    inputs = [row[key] for key in ('n', 'mode', 'holes')]
    return '-'.join(map(str, inputs)), inputs, row['result']


def grade_history(panels):
    traces = json.loads(gzip.decompress((HERE / 'original-traces.json.gz').read_bytes()))
    count = 0
    for panel in panels:
        role = panel['name']
        for row in ORIGINAL[role]['rows']:
            name, inputs, _ = shape(panel['family'], row)
            for arm in ('vive', 'rust'):
                trace = traces[role][name + '-' + arm]
                argv = [str(x) for x in inputs]
                if panel['family'] == 'list':
                    argv = [arm, *argv]
                if trace['argv'] != argv or trace['events'] != ['Ir'] or trace['totals'] != [row[arm]]:
                    raise ValueError(f'{role}/{name}/{arm} disagrees with its physical trace')
                count += 1
    return count


def measure(products, family, case, row, directory, valgrind):
    name, inputs, expected = shape(family, row)
    argv = list(map(str, inputs))
    if family == 'heap':
        oracle = subprocess.check_output([products / 'oracle'], input=' '.join(argv) + '\n', text=True).strip()
        if oracle != expected:
            raise ValueError(f'{case}/{name} returned a different heap owner')
    records = []
    for arm in ('vive', 'rust'):
        program = [products / arm, *argv] if family == 'heap' else [products / 'regions', arm, *argv]
        stem = f'{case}-{name}-{arm}'
        path = directory / (stem + '.callgrind')
        result = subprocess.run([valgrind, '--tool=callgrind', '--instr-atstart=no',
                                 '--callgrind-out-file=' + str(path), *program],
                                capture_output=True, text=True, check=True)
        (directory / (stem + '.stdout')).write_text(result.stdout)
        (directory / (stem + '.stderr')).write_text(result.stderr)
        if result.stdout.strip() != expected:
            raise ValueError(f'{stem} returned {result.stdout.strip()}, expected {expected}')
        ir = int(re.search(r'^totals: (\d+)$', path.read_text(), re.M)[1])
        collected = int(re.search(r'Collected\s*:\s*([\d,]+)', result.stderr)[1].replace(',', ''))
        if ir != collected or not ir:
            raise ValueError(f'{stem} has inconsistent Callgrind totals')
        records.append({'stage': case, 'case': name, 'arm': arm, 'inputs': inputs,
                        'result': expected, 'Ir': ir, 'original_Ir': row[arm]})
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=QUICK)
    arguments(parser)
    parser.add_argument('--profile', choices=('quick', 'original'), default='quick')
    parser.add_argument('--stage', action='append', choices=[p['name'] for p in PANELS])
    parser.add_argument('--case', action='append', help='historical heap name or list n-mode-holes')
    parser.add_argument('--history-only', action='store_true')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--valgrind', default='valgrind')
    args = parser.parse_args()
    panels = [p for p in PANELS if p['family'] == args.family]
    historical = grade_history(panels)
    if args.history_only:
        print(json.dumps({'family': args.family, 'physical_original_marks': historical}))
        return
    default_stages, default_case = QUICK[args.family]
    stages = args.stage or (default_stages if args.profile == 'quick' else [p['name'] for p in panels])
    cases = args.case or ([default_case] if args.profile == 'quick' else None)
    with tempfile.TemporaryDirectory() as tmp:
        output = (args.artifacts or Path(tmp)).resolve()
        output.mkdir(parents=True, exist_ok=True)
        records = []
        for panel in panels:
            if panel['name'] not in stages:
                continue
            products = prepare(panel, args.repo.resolve(), args.cache.resolve(),
                               (args.issuers or args.cache).resolve(), args.lake, args.cc, args.rustc)
            for row in ORIGINAL[panel['name']]['rows']:
                if cases is None or shape(args.family, row)[0] in cases:
                    records.extend(measure(products, args.family, panel['name'], row, output, args.valgrind))
        if not records:
            parser.error('no original row matches this stage and case')
        report = {'family': args.family, 'profile': args.profile, 'physical_original_marks': historical,
                  'fresh_marks': len(records), 'exact_instruction_matches': sum(r['Ir'] == r['original_Ir'] for r in records),
                  'rows': records}
        (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report))


if __name__ == '__main__':
    main()
