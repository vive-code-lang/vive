"""Compare complete nativeC exports with an opt-in family defined inline or in its own file."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.compiler_exports.replay import observe_ir
from benchmarks.toolchain_sources import issuer_lock, prepare_core, restore_program

ORIGINAL = json.loads((HERE / 'original.json').read_text())
ISSUERS = {'historical': ORIGINAL['issuer'], 'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
           'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}
LIBRARY = 'core/std/owned_hash_map.vive'


def compiler(args, role):
    supplied = {'historical': args.original_core, 'before': args.before_core, 'after': args.core}[role]
    root = supplied.resolve() if supplied else prepare_core(args.repo, args.cache, ISSUERS[role])
    if not (root / '.lake/build/bin/nativeC').is_file():
        with issuer_lock(root.parent / 'policy-export'):
            subprocess.run(['lake', 'build', 'nativeC'], cwd=root, check=True)
    return root


def profiled_command(argv, trace, check_only):
    if check_only:
        return argv
    return ['valgrind', '--quiet', '--tool=callgrind', '--cache-sim=no', '--branch-sim=no',
            '--callgrind-out-file=' + str(trace), *argv]


def issue(args, role, form, out, repeat):
    core = compiler(args, role)
    revision = ORIGINAL['sources'][form]
    directory = out / role / form
    library = restore_program(args.repo, revision, LIBRARY, directory, unified=(role == 'after'))
    client = library.with_name('client.vive')
    client.write_bytes((HERE / 'client.vive').read_bytes())
    source = [p.read_text() for p in library.parent.rglob('*.vive')]
    exports, objects, counters, reference_counters = [], [], [], []
    for sample in range(repeat):
        argv = [core / '.lake/build/bin/nativeC', 'export', client, 'default_history', 'vive_history']
        trace = directory / f'export-{sample}.callgrind'
        argv = profiled_command(argv, trace, args.check_only)
        sample_dir = directory / f'sample-{sample}'
        sample_dir.mkdir(exist_ok=True)
        generated = sample_dir / 'unit.c'
        with generated.open('wb') as stream:
            subprocess.run(argv, stdout=stream, check=True, cwd=core)
        obj = sample_dir / 'unit.o'
        with generated.open('rb') as source_bytes:
            subprocess.run([args.clang, '-std=c11', '-O3', '-march=x86-64-v3', '-I', core / 'runtime',
                            '-x', 'c', '-', '-c', '-o', obj], stdin=source_bytes, check=True)
        exports.append(generated)
        objects.append(obj)
        if not args.check_only:
            counters.append(observe_ir(trace)['guest_instructions'])
        if args.reference_control:
            reference_trace = directory / f'reference-{sample}.callgrind'
            command = [core / '.lake/build/bin/nativeC', 'reference', client, 'default_history',
                       '0', '0', '0', '0', '--fuel', '2000000']
            observed = subprocess.check_output(profiled_command(command, reference_trace, args.check_only),
                                               cwd=core, text=True)
            if json.loads(observed) != {'status': 'ok', 'result': 7}:
                raise ValueError(f'empty default map result: {observed}')
            if not args.check_only:
                reference_counters.append(observe_ir(reference_trace)['guest_instructions'])
    row = dict(role=role, form=form, issuer=ISSUERS[role], source=revision, guest_Ir=counters,
                loaded_files=len(source), loaded_source_bytes=sum(len(s.encode()) for s in source),
                loaded_procedures=sum(len(re.findall(r'^(?:(?:private|foreign|trusted|nounwind) )*proc ', s, re.M)) for s in source),
                generated_c_bytes=exports[0].stat().st_size, object_file_bytes=objects[0].stat().st_size)
    if args.reference_control:
        row['empty_map_reference'] = dict(guest_Ir=reference_counters, result=7)
    return row, exports, objects


def run(args, out):
    roles = args.role or (tuple(ISSUERS) if args.full else ('historical',))
    forms = args.form or tuple(ORIGINAL['sources'])
    repeat = args.samples or (2 if args.full else 1)
    rows, equality = [], {}
    for role in roles:
        units, objects = [], []
        for form in forms:
            row, cfiles, ofiles = issue(args, role, form, out, repeat)
            rows.append(row)
            units.extend(cfiles)
            objects.extend(ofiles)
        equality[role] = dict(generated_c_equal=len({p.read_bytes() for p in units}) == 1,
                              objects_equal=len({p.read_bytes() for p in objects}) == 1)
    return dict(study='core-family-policy-export-instructions', original=ORIGINAL, rows=rows, equality=equality,
                check_only=args.check_only, selected_samples=repeat)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=ROOT / '.research-cache/family-policy-exports')
    parser.add_argument('--original-core', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--clang', default='clang-18')
    parser.add_argument('--role', action='append', choices=ISSUERS)
    parser.add_argument('--form', action='append', choices=ORIGINAL['sources'])
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--samples', type=int)
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--reference-control', action='store_true',
                        help='also count an empty checked map call through the reference executor')
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-policy-export-') as temp:
        report = run(args, (args.artifacts or Path(temp)).resolve())
    body = json.dumps(report, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(body)
    else:
        print(body, end='')


if __name__ == '__main__':
    main()
