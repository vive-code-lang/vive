"""Count the complete registered Rust76 CID operation on the canonical 334-byte parent."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / 'core/bench/owned-vector')]
from benchmarks.studies.core.checked_lanes_cid.prepare import build, options, resolve, source
from benchmarks.studies.stdlib.text_program import direct_programs
from scoped_ir import read

EXPECTED = '128 original 334-byte parent block CIDs matched bafyreif4yfkwyuo56dpvnp22y2sx73yrkih2pczacbkbqm6hkchkzaklxq'


def selection(args, panels):
    if args.comparison == 'matched':
        return [{'panel': 'frozen', 'role': r, 'cc': cc, 'original': None, 'argv_bytes': 80}
                for r, cc in [('before', 'clang-18'), ('after', 'clang-18'), ('cpp', 'clang++-18'), ('rust', 'rustc')]]
    selected = panels if args.all else [next(panel for panel in panels if panel['panel'] == (args.panel or '25260'))]
    rows = []
    for panel in selected:
        for original in panel['observations']:
            role = original['role']
            cc = next((compiler for compiler in ('clang-18', 'gcc-13') if compiler in original['program']), 'rustc')
            if not args.all and not args.panel and cc != 'clang-18':
                continue
            role = panel['issuers'][role][:8] if role != 'rust-stock' else 'rust'
            rows.append({'panel': panel['panel'], 'role': role, 'cc': cc, 'original': original['Ir'],
                         'argv_bytes': len(original['argv'][0].encode()), 'member': original['member']})
    return rows


def observe(args, numbered, programs, sample):
    index, row = numbered
    image = programs[index]
    argv = [image, sample]
    native = subprocess.check_output(argv, text=True).splitlines()
    if native[-1] != EXPECTED:
        raise RuntimeError(native)
    result = dict(row, native=native)
    if not args.check_only:
        profile = args.out / f'{index:03d}-{row["role"]}-{row["cc"]}.cg'
        with subprocess.Popen(['valgrind', '--tool=callgrind', '--instr-atstart=no',
                               '--callgrind-out-file=' + str(profile), *argv],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as child:
            output, errors = child.communicate()
            if child.returncode or output.splitlines()[-1:] != [EXPECTED]:
                raise RuntimeError((argv, output, errors))
            pid, instructions, _ = read(profile)
            command = next(line[5:].strip() for line in profile.read_text().splitlines() if line.startswith('cmd:'))
            if pid != child.pid or command != ' '.join(map(str, argv)) or not 0 < instructions < 2**63:
                raise RuntimeError((child.pid, pid, command, instructions))
        result.update(Ir=instructions, guest=output.splitlines(), original_equal=instructions == row['original'])
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options(p)
    p.add_argument('--panel', help='one original source comparison')
    p.add_argument('--all', action='store_true', help='all 12 original compiler comparisons')
    p.add_argument('--comparison', choices=('historical', 'matched'), default='historical')
    p.add_argument('--check-only', action='store_true')
    p.add_argument('--history', action='store_true', help='read all original PID/argv and marked counts')
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--out', type=Path)
    args = p.parse_args()
    resolve(args)
    with gzip.open(HERE / 'original.json.gz', 'rt') as stream:
        panels = json.load(stream)
    if args.history:
        print(json.dumps(panels, indent=2))
        return
    started = time.monotonic()
    rows = selection(args, panels)
    args.out = (args.out or args.cache / 'cid/results').resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    targets = {(r['role'], r['cc']): None for r in rows}
    for role, cc in targets:
        targets[role, cc] = build(args, role, cc)
    sample = source(args, all(r['role'] == 'rust' for r in rows)) / 'bench-inputs/block_sha256/parent.cbor'
    with tempfile.TemporaryDirectory(prefix='cid-') as tmp:
        calls = {i: (targets[r['role'], r['cc']], r['argv_bytes']) for i, r in enumerate(rows)}
        programs = direct_programs(Path(tmp), calls)
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results = list(workers.map(lambda item: observe(args, item, programs, sample), enumerate(rows)))
    report = {'panels': len({r['panel'] for r in rows}), 'observations': len(rows), 'unique_programs': len(targets),
              'complete_outputs': len(results), 'original_Ir_matches': sum(r.get('original_equal', False) for r in results),
              'seconds': time.monotonic() - started, 'results': results}
    (args.out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f"{report['complete_outputs']} complete 334-byte CID outputs, {report['original_Ir_matches']} original instruction matches")


if __name__ == '__main__':
    main()
