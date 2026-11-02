"""Measure the recorded owning cached-key and scoped word-sort source treatments."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.marked import marked_instructions
from benchmarks.studies.stdlib.sort_marks import products

PANELS = json.loads((HERE / 'panels.json').read_text())
ORIGINAL = json.loads(gzip.decompress((HERE / 'originals.json.gz').read_bytes()))
ROLES = ('historical', 'previous-generic', 'previous-word', 'before', 'after', 'rust', 'cpp')


def run(args, output):
    panel = PANELS[args.study]
    original = ORIGINAL[panel['directory']]
    cases = {row['case']: row for row in original['rows']}
    selected = args.case or (sorted(cases) if args.full else [panel['default']])
    if args.list_cases:
        return {'study': args.study, 'cases': {name: cases[name]['args'] for name in sorted(cases)}}
    roles = args.role or (ROLES if panel['family'] == 'owning' else ('historical', 'before', 'after', 'rust', 'cpp'))
    if panel['family'] == 'word' and any(r.startswith('previous-') for r in roles):
        raise SystemExit('Previous provider roles belong to the owning cached-key panels.')
    if 'rust' in roles or panel['family'] == 'owning':
        if not args.rustc:
            args.rustc = products.execute(['rustup', 'which', '--toolchain', '1.88.0', 'rustc']).strip()
    args.tools = {name: products.execute([tool, '--version']).splitlines()[0]
                  for name, tool in [('clang', args.cc), ('clang++', args.cxx if 'cpp' in roles else None), ('rustc', args.rustc)] if tool}
    output.mkdir(parents=True, exist_ok=True)
    profiles = output / 'profiles'
    profiles.mkdir(exist_ok=True)
    directions = {c.split('-')[2] for c in selected} if panel['family'] == 'word' else {None}
    actors = {(role, d): products.actor(args, panel, role, d) for role in roles for d in sorted(directions)}
    past = {(r['role'], r['case']): r['Ir'] for r in original['rows']}
    historic_role = {'historical': 'vive' if panel['family'] == 'word' else 'generic-word', 'cpp': 'clang'}
    def observe(job):
        role, name = job
        case = cases[name]
        env = os.environ.copy()
        env.pop('VIVE_SORT_ONLY', None)
        stdin = None
        if panel['family'] == 'word':
            _, _, direction, window = name.split('-')
            if window == 'sort':
                env['VIVE_SORT_ONLY'] = '1'
            command = [actors[role, direction]]
            stdin = ' '.join(map(str, case['args'])) + '\n'
        else:
            command = [actors[role, None], *case['args']]
        if args.check_only:
            text = products.execute(command, input=stdin, env=env)
            value = None
        else:
            text, value = marked_instructions(command, profiles / f'{role}-{name}.callgrind', stdin=stdin, env=env)
        output_words = list(map(int, text.split()))
        witness = output_words if panel['family'] == 'word' else output_words[:1]
        if witness != case['witness']:
            raise ValueError((args.study, name, role, 'ordered output digest', witness, case['witness']))
        row = dict(case=name, role=role, args=case['args'], witness=witness, guest_Ir=value)
        original_ir = past.get((historic_role.get(role, role), name))
        if original_ir is not None:
            row['historical_Ir'] = original_ir
            if value is not None:
                row['Ir_delta'] = value - original_ir
        return row
    jobs = [(role, name) for role in roles for name in selected]
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        rows = list(workers.map(observe, jobs))
    return dict(study=args.study, panel=panel['directory'], checked_source=products.RECIPES[panel['source']]['revision'],
                source_base=products.RECIPES[panel['source']]['base'], historical_issuer=panel['issuer'],
                historical_issuer_basis=panel['issuer_basis'], tools=args.tools,
                before=products.BEFORE, after=products.AFTER, check_only=args.check_only, rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study', choices=PANELS)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/sort-marks')
    parser.add_argument('--issuer-cache', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--sdk', action='append', default=[], metavar='REVISION=CORE_DIR')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--cxx', default='clang++-18')
    parser.add_argument('--rustc')
    parser.add_argument('--role', action='append', choices=ROLES)
    parser.add_argument('--case', action='append')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--fresh', action='store_true', help='rebuild the selected native actors')
    parser.add_argument('--list-cases', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    args.issuer_cache = args.issuer_cache or args.cache
    args.sdk = {k: Path(v) for k, v in (item.split('=', 1) for item in args.sdk)}
    with tempfile.TemporaryDirectory(prefix='vive-sort-marks-') as tmp:
        report = run(args, (args.artifacts or Path(tmp)).resolve())
    text = json.dumps(report, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text)
    else:
        print(text, end='')


if __name__ == '__main__':
    main()
