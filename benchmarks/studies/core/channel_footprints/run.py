"""Observe typed and phase-erased resource channels and the data-only wire-choice provider on Linux."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.channel_footprints.prepare import (
    AFTER, BEFORE, CASE, CHOICE, CHOICE_PARENT, CHOICE_REPORT, DELEGATE, DELEGATE_ISSUER, PROTECTED,
    REPORT, SESSION, TYPED, WIRE, WORD, client_view, issuer, provider)

STUDIES = {'owned-channel': 'core-owned-channel-footprints', 'typed-wire': 'core-typed-wire-footprints',
           'wire-choice': 'core-wire-choice-products', 'field-projections': 'core-owned-channel-field-projections',
           'delegation': 'core-typed-wire-delegation-products'}
ROOTS = [('ownership', 'probe'), ('ownership', 'receiver_gone'), ('join', 'exchange'),
         ('join', 'burst'), ('outcomes', 'outcomes'), ('nested', 'nested')]


def original(args, revision, path):
    return subprocess.check_output(['git', '-C', args.repo, 'show', revision + ':' + path], text=True)


def tsv(data):
    return list(csv.DictReader(io.StringIO(data), delimiter='\t'))


def cohort(core, source, directory):
    directory.mkdir(parents=True, exist_ok=True)
    cases = source / 'bench/concurrency/owned-channel'
    library = source / 'std/owned_channel.vive'
    for name, procedure in ROOTS:
        argv = [core / '.lake/build/bin/nativeC', 'export', cases / (name + '.vive'), procedure, 'vive_' + procedure]
        if name not in ('outcomes', 'nested'):
            argv.extend(['--trust-foreign-module', library])
        with (directory / (procedure + '.c')).open('wb') as output:
            subprocess.run(argv, stdout=output, check=True)


def field_matches(reference, measured, keys, fields):
    expected = {tuple(r[k] for k in keys): r for r in reference}
    comparisons = []
    for row in measured:
        key = tuple(row[k] for k in keys)
        comparisons.append({**dict(zip(keys, key)), **{
            field: {'original': int(expected[key][field]), 'fresh': int(row[field]),
                    'delta': int(row[field]) - int(expected[key][field])} for field in fields}})
    return comparisons


def session(args, role, output):
    owned = args.selection != 'typed-wire'
    source = SESSION if owned else WORD
    revision = {'historical': PROTECTED if owned else WORD, 'before': BEFORE, 'after': AFTER}[role]
    core = issuer(args, revision, role)
    view = client_view(args, source, role, core)
    case = view / 'bench/concurrency/owned-channel'
    root = output / role
    units = root / 'cohort'
    footprint = root / 'footprint'
    cohort(core, view, units)
    argv = [sys.executable, case / 'footprint.py', footprint, '--cohort', units,
            '--clang', args.clang, '--bin', core / '.lake/build/bin']
    root.mkdir(parents=True, exist_ok=True)
    with (root / 'footprint.log').open('w') as log:
        subprocess.run(argv, stdout=log, check=True)
    sizes = tsv((footprint / 'footprint.tsv').read_text())
    audits = {flavor: (footprint / flavor / 'audit.out').read_text().strip() for flavor in ('typed', 'erased')}
    components = {}
    for flavor in ('typed', 'erased'):
        components[flavor] = {}
        for opt in ('O3', 'Oz'):
            symbols = (footprint / flavor / (opt + '.o.nm')).read_text().splitlines()
            components[flavor][opt] = {fields[3]: int(fields[1], 16) for line in symbols
                                       if len(fields := line.split()) == 4 and fields[2] in ('T', 't')}
    result = dict(source_revision=source, compiler_revision=revision, provider_revision=revision,
                  worker_placement=args.worker_placement, linked_audits=audits, footprint=sizes,
                  generated_object_symbols=components)
    if role == 'historical':
        record = CASE + '/results/footprint.tsv' if owned else 'core/bench/concurrency/typed-wire/word-footprint.tsv'
        result['historical_extents'] = field_matches(
            tsv(original(args, REPORT, record)), sizes, ['library', 'opt', 'product'], ['text_bytes', 'file_bytes'])
    if args.selection == 'field-projections':
        target = root / 'projections'
        with (root / 'projections.log').open('w') as log:
            subprocess.run([sys.executable, case / 'projection.py', target, '--cohort', units, '--footprint', footprint,
                            '--clang', args.clang], stdout=log, check=True)
        rows = tsv((target / 'results.tsv').read_text())
        result['field_projections'] = rows
        result['projection_audits'] = {name: (target / name / 'audit.out').read_text().strip()
                                       for name in ('original', 'sender', 'message', 'both')}
        result['historical_projections'] = field_matches(
            tsv(original(args, REPORT, CASE + '/results/field-projections.tsv')), rows,
            ['mode', 'optimization'], ['text', 'root', 'producer'])
    return result


def wire(args, role, output):
    record = json.loads(original(args, CHOICE_REPORT, WIRE + '/results.json'))['data_only_sizes']
    providers = [('0779', CHOICE_PARENT), ('choice', CHOICE)] if role == 'historical' else [(role, BEFORE if role == 'before' else AFTER)]
    sizes = []
    for label, revision in providers:
        source = provider(args, revision)
        runtime = source / 'runtime'
        dest = output / role / label
        dest.mkdir(parents=True, exist_ok=True)
        layout = dest / 'layout'
        subprocess.run([args.clang, '-std=c11', '-pthread', '-I', runtime, HERE / 'layout.c', '-o', layout], check=True)
        queue, offset, slot = map(int, subprocess.check_output([layout], text=True).split())
        for opt in ('-O3', '-Oz'):
            exe = dest / (opt[1:] + '.exe')
            argv = [args.clang, '-std=c11', opt, '-pthread', '-ffunction-sections', '-fdata-sections', '-I', runtime,
                    '-Wl,--gc-sections,--build-id=none', '-s', source / 'bench/concurrency/wire-choice/size-data.c',
                    runtime / 'owned_channel.c', '-o', exe]
            subprocess.run(argv, check=True)
            subprocess.run([exe], check=True)
            sections = subprocess.check_output(['size', '-A', exe], text=True)
            (dest / (opt[1:] + '.sections')).write_text(sections)
            text_bytes = sum(int(row.split()[1]) for row in sections.splitlines() if row.startswith('.text'))
            sizes.append(dict(source=label, provider_revision=revision, optimization=opt, file_bytes=exe.stat().st_size,
                              text_bytes=text_bytes, queue_bytes=queue, slot_offset=offset, slot_bytes=slot, exit_status=0))
    result = dict(data_only_sizes=sizes)
    if role == 'historical':
        result['historical_extents'] = field_matches(
            record, sizes, ['source', 'optimization'], ['file_bytes', 'text_bytes', 'queue_bytes', 'slot_offset', 'slot_bytes'])
    return result


def delegation(args, role, output):
    revision = {'historical': DELEGATE_ISSUER, 'before': BEFORE, 'after': AFTER}[role]
    core = issuer(args, revision, role)
    view = client_view(args, DELEGATE, role, core)
    directory = output / role
    tools = directory / 'tools'
    tools.mkdir(parents=True, exist_ok=True)
    for name, cc in [('gcc', args.gcc), ('clang-18', args.clang)]:
        path = tools / name
        if path.is_symlink():
            path.unlink()
        path.symlink_to(Path(shutil.which(cc) or cc).absolute())
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ['PATH'])
    with (directory / 'build.log').open('w') as log:
        subprocess.run([sys.executable, view / 'bench/concurrency/typed-wire/delegation_size.py', directory,
                        '--cc', 'gcc', '--cc', 'clang-18'], env=env, stdout=log, check=True)
    rows = tsv((directory / 'sizes.tsv').read_text())
    outcomes = {cc: (directory / (cc + '-protocol') / 'observations.log').read_text().splitlines()
                for cc in ('gcc', 'clang-18')}
    result = dict(source_revision=DELEGATE, compiler_revision=revision, provider_revision=revision,
                  worker_placement=args.worker_placement,
                  gcc=subprocess.check_output(['gcc', '--version'], env=env, text=True).splitlines()[0],
                  products=rows, matched_protocol_and_element_histories=outcomes)
    if role == 'historical':
        result['historical_extents'] = field_matches(
            tsv(original(args, DELEGATE, TYPED + '/delegation-size.tsv')), rows, ['cc', 'flags', 'channel_type'],
            ['object_text', 'linked_text', 'stripped_file', 'same_stripped_image'])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('selection', choices=STUDIES)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', type=Path, default=Path(tempfile.gettempdir()) / 'vive-channel-footprints')
    parser.add_argument('--issuer-cache', type=Path)
    parser.add_argument('--before-core', type=Path)
    parser.add_argument('--core', type=Path)
    parser.add_argument('--clang', default=os.getenv('CC') or shutil.which('clang-18') or 'clang')
    parser.add_argument('--gcc', default=shutil.which('gcc-13') or 'gcc', help='GCC for the delegated receiver products')
    parser.add_argument('--role', action='append', choices=['historical', 'before', 'after'])
    parser.add_argument('--full', action='store_true', help='add pre-/post-unification products where applicable')
    parser.add_argument('--check-only', action='store_true', help='run the default checked historical products')
    parser.add_argument('--worker-placement', choices=['source', 'reverse'], default='source',
                        help='exchange the disjoint source workers and their left/right-only outcomes')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.cache = args.cache.resolve()
    args.issuer_cache = (args.issuer_cache or args.cache).resolve()
    roles = args.role or (['historical', 'before', 'after'] if args.full and args.selection != 'field-projections' else ['historical'])
    if args.worker_placement == 'reverse' and (args.selection not in ('owned-channel', 'typed-wire', 'delegation') or 'historical' in roles):
        parser.error('select before and/or after in a session or delegated receiver to compare worker placement')
    if args.selection == 'field-projections' and roles != ['historical']:
        parser.error('the field substitutions address two specific historical send wrappers')
    observer = {'wire-choice': wire, 'delegation': delegation}.get(args.selection, session)
    with tempfile.TemporaryDirectory() as temp:
        output = args.artifacts.resolve() if args.artifacts else Path(temp)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            actors = {role: pool.submit(observer, args, role, output) for role in roles}
            reports = {role: future.result() for role, future in actors.items()}
    result = dict(study=STUDIES[args.selection], platform=platform.platform(),
                  clang=subprocess.check_output([args.clang, '--version'], text=True).splitlines()[0], roles=reports)
    body = json.dumps(result, indent=2) + '\n'
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(body)
        print(f"{result['study']}: completed {', '.join(roles)}")
    else:
        print(body, end='')


if __name__ == '__main__':
    main()
