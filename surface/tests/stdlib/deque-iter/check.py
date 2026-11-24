#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the borrowed deque iterator histories on Core and native C."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[3]
CORE = ROOT / 'core'
OBSERVER = PACKET.parent / 'vector-views/observer.c'

# The word ring has eight bytes and one occupancy byte per slot. An event
# identifies the originating allocation attempt, its size, and resize retirement.
INITIAL_RING = [0, 36, False]
NATIVE_EVENTS = {
    'full-pass-iter': ([36], [INITIAL_RING]),
    'early-exit-close': ([36, 72], [[0, 36, True], [1, 72, False]]),
    'alternating-meet': ([36], [INITIAL_RING]),
    'window-range-wrap': ([36], [INITIAL_RING]),
    'exhaust-reuse': ([36], [INITIAL_RING]),
    'init-refused': ([36], []),
    'growth-refused': ([36, 72], [INITIAL_RING]),
}


def replay_cases(packet):
    frozen = {row['id']: row for row in packet['cases']}
    # Reuse exactly the early-close inputs for the refusal probe in QUALIFIED.md.
    words = [2, 0, 0, 0]
    growth_refused = dict(id='growth-refused', inputs=frozen['early-exit-close']['inputs'],
                          deny_allocation=1, words=words, reference_expected=dict(
                              status='returned', words=words, allocation_attempts=2,
                              elements_held=0, fault=None))
    cases = [*packet['cases'], growth_refused]
    if len(cases) != len(NATIVE_EVENTS) or {row['id'] for row in cases} != NATIVE_EVENTS.keys():
        raise RuntimeError('iterator case IDs differ from the native event expectations')
    return cases


def native_expected(case):
    requests, frees = NATIVE_EVENTS[case['id']]
    return dict(status='returned', words=case['words'], raw_words=case['words'],
                allocation_attempts=len(requests), requested_bytes=requests,
                free_calls=len(frees), free_events=frees, successful_allocations=len(frees),
                released_blocks=len(frees), live_blocks=0)


def observer_source():
    # Adapt the existing physical observer's input and call only. Its allocator
    # always moves successful reallocations and keeps the original live on denial.
    prior_input = '''    uint64_t mode,first,second,raw;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &mode,&first,&second,&raw,&denied)==5) {'''
    deque_input = '''    uint64_t mode, first, second, third, fourth;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &mode, &first, &second, &third, &fourth, &denied) == 6) {'''
    prior_call = 'vive_vector(mode,first,second,raw,words,words+1,words+2,words+3)'
    deque_call = 'vive_deque_iter(mode, first, second, third, fourth, words, words+1, words+2, words+3)'
    source = OBSERVER.read_text()
    for prior, replacement in ((prior_input, deque_input), (prior_call, deque_call)):
        if source.count(prior) != 1:
            raise RuntimeError(f'{OBSERVER.name} changed its input or entry call')
        source = source.replace(prior, replacement)
    return source


def check_rows(stdout, cases, expected, label):
    try:
        rows = [json.loads(line) for line in stdout.splitlines()]
    except json.JSONDecodeError as error:
        raise RuntimeError(f'{label}: invalid JSON result row') from error
    if len(rows) != len(cases):
        raise RuntimeError(f'{label}: expected {len(cases)} rows, observed {len(rows)}')
    for case, actual, wanted in zip(cases, rows, expected):
        if actual != wanted:
            raise RuntimeError(f'{label}/{case["id"]}: expected {wanted!r}, observed {actual!r}')
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = Path(shutil.which(args.cc) or args.cc).absolute()
    output = args.output.resolve()
    output.mkdir()
    env = {**os.environ, 'PATH': os.environ['PATH'] + os.pathsep + str(lake.parent),
           'ASAN_OPTIONS': 'detect_leaks=1:abort_on_error=1',
           'UBSAN_OPTIONS': 'halt_on_error=1:print_stacktrace=1'}
    report = dict(status='running', commands=[], reference=0, native=0)

    def save():
        (output / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(directory, label, command, stdin=None):
        argv = list(map(str, command))
        result = subprocess.run(argv, cwd=CORE, env=env, input=stdin, text=True,
                                capture_output=True, timeout=120)
        (directory / (label + '.stdout')).write_text(result.stdout)
        (directory / (label + '.stderr')).write_text(result.stderr)
        step = str((directory / label).relative_to(output))
        report['commands'].append(dict(label=step, argv=argv, exit=result.returncode))
        save()
        if result.returncode != 0:
            raise RuntimeError(f'{step} exited {result.returncode}: {result.stderr.strip()}')
        return result.stdout

    try:
        report['base_revision'] = run(output, 'git-revision', ['git', '-C', ROOT, 'rev-parse', 'HEAD']).strip()
        report['lake'] = run(output, 'lake-version', [lake, '--version']).strip()
        report['cc'] = run(output, 'cc-version', [cc, '--version']).splitlines()[0]
        packet = json.loads((PACKET / 'CASES.json').read_text())
        cases = replay_cases(packet)
        arguments = [','.join(map(str, row['inputs'])) + '/' + str(row['deny_allocation']) for row in cases]
        tape = ''.join(' '.join(map(str, [*row['inputs'], row['deny_allocation']])) + '\n' for row in cases)
        source = output / 'application.vive'
        (output / 'std').mkdir()
        shutil.copyfile(PACKET / source.name, source)
        shutil.copyfile(ROOT / 'surface/std/deque.vive', output / 'std/deque.vive')
        provider = ROOT / packet['provider']
        binaries = CORE / '.lake/build/bin'
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
        run(output, 'provider-check', [binaries / 'vive', 'check', provider])
        run(output, 'surface-check', [ROOT / 'surface/vive', 'check', source, *options])
        for mode in ('inline', 'shared'):
            directory = output / mode
            directory.mkdir()
            lowered = directory / 'lowered.vive'
            source_map = directory / 'source-map.json'
            run(directory, 'surface-export', [ROOT / 'surface/vive', 'emit-core-export', source,
                '--entry', packet['entry'], '--calls', mode, '--output', lowered, '--map', source_map, *options])
            if not json.loads(source_map.read_text())['mappings']:
                raise RuntimeError(f'{mode}: empty Surface source map')
            run(directory, 'core-check', [binaries / 'vive', 'check', lowered])
            reference = run(directory, 'reference', [lake, 'env', 'lean', '--run',
                ROOT / packet['reference'], lowered, *arguments])
            report['reference'] += check_rows(reference, cases,
                [row['reference_expected'] for row in cases], f'{mode} Reference')
            unit = run(directory, 'native-export', [binaries / 'nativeC', 'export', lowered,
                                                    'surface_export', 'vive_deque_iter'])
            (directory / 'unit.c').write_text(unit)
            observer = directory / 'observer.c'
            observer.write_text(observer_source())
            profiles = {'O0': ['-O0'], 'O2': ['-O2'],
                        'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                                      '-fno-sanitize-recover=all', '-fno-omit-frame-pointer',
                                      '-fno-pie', '-no-pie']}
            for profile, flags in profiles.items():
                binary = directory / profile
                run(directory, f'{profile}-build', [cc, '-std=c11', *flags,
                    '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration',
                    '-I', CORE / 'runtime', observer, '-o', binary])
                observed = run(directory, profile, [binary], tape)
                report['native'] += check_rows(observed, cases, [native_expected(row) for row in cases],
                                               f'{mode} {profile}')
        report['status'] = 'passed'
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        save()
        print(json.dumps({key: report[key] for key in ('status', 'reference', 'native')}))


if __name__ == '__main__':
    main()
