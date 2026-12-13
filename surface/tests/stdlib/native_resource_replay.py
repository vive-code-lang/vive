#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay frozen Surface resource histories on Core and native C."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


STDLIB = Path(__file__).resolve().parent
ROOT = STDLIB.parents[2]
CORE = ROOT / 'core'
OBSERVER = STDLIB / 'vector-views/observer.c'


def replay_cases(packet, denials):
    cases = packet['cases']
    frozen = {row['id']: row for row in cases}
    extras = [
        dict(id=f'{case_id}-deny-{attempt}', inputs=frozen[case_id]['inputs'],
             deny_allocation=attempt, words=words,
             reference_expected=dict(status='returned', words=words,
                                     allocation_attempts=attempt + 1, elements_held=0, fault=None))
        for case_id, attempt, words in denials
    ]
    return [*cases, *extras]


def native_expected(case, events):
    requests, frees = events[case['id']]
    return dict(status='returned', words=case['words'], raw_words=case['words'],
                allocation_attempts=len(requests), requested_bytes=requests,
                free_calls=len(frees), free_events=frees, successful_allocations=len(frees),
                released_blocks=len(frees), live_blocks=0)


def observer_source(symbol, arity):
    # Adapt the existing physical observer's input and call only. Its allocator
    # always moves successful reallocations and keeps the original live on denial.
    prior_input = '''    uint64_t mode,first,second,raw;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %d",
                 &mode,&first,&second,&raw,&denied)==5) {'''
    inputs = ','.join(f'x{i}' for i in range(arity))
    refs = ','.join(f'&x{i}' for i in range(arity))
    fmt = '"%" SCNu64 ' + '" %" SCNu64 ' * (arity - 1) + '" %d"'
    scanner = f'    uint64_t {inputs};\n    while (scanf({fmt},{refs},&denied)=={arity+1}) {{'
    prior_call = 'vive_vector(mode,first,second,raw,words,words+1,words+2,words+3)'
    resource_call = f'{symbol}({inputs},words,words+1,words+2,words+3)'
    source = OBSERVER.read_text()
    for prior, replacement in ((prior_input, scanner), (prior_call, resource_call)):
        if source.count(prior) != 1:
            raise RuntimeError('vector-views observer changed its input or entry call')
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


def replay_parser(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang')
    return parser


def replay(args, name, events, denials=(), *, source='application.vive'):
    packet_dir = STDLIB / name
    symbol = 'vive_' + name.replace('-', '_')
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = Path(shutil.which(args.cc) or args.cc).absolute()
    output = args.output.resolve()
    output.mkdir()
    env = {**os.environ, 'VIVE_LIBRARY_ROOT': str(ROOT),
           'ASAN_OPTIONS': 'detect_leaks=1:abort_on_error=1',
           'UBSAN_OPTIONS': 'halt_on_error=1:print_stacktrace=1'}
    report = dict(status='running', packet=name, commands=[], reference=0, native=0)

    def save():
        (output / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, command, stdin=None):
        argv = list(map(str, command))
        result = subprocess.run(argv, cwd=CORE, env=env, input=stdin, text=True,
                                capture_output=True, timeout=120)
        (output / (label + '.stdout')).write_text(result.stdout)
        (output / (label + '.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=argv, exit=result.returncode))
        save()
        if result.returncode != 0:
            raise RuntimeError(f'{label} exited {result.returncode}: {result.stderr.strip()}')
        return result.stdout

    try:
        report['base_revision'] = run('git-revision', ['git', '-C', ROOT, 'rev-parse', 'HEAD']).strip()
        report['lake'] = run('lake-version', [lake, '--version']).strip()
        report['cc'] = run('cc-version', [cc, '--version']).splitlines()[0]
        packet = json.loads((packet_dir / 'CASES.json').read_text())
        cases = replay_cases(packet, denials)
        case_ids = [row['id'] for row in cases]
        if events is not None and (len(case_ids) != len(events) or set(case_ids) != events.keys()):
            raise RuntimeError('packet case IDs differ from the native event expectations')
        report['case_ids'] = case_ids
        arguments = [','.join(map(str, row['inputs'])) + '/' + str(row['deny_allocation']) for row in cases]
        tape = ''.join(' '.join(map(str, [*row['inputs'], row['deny_allocation']])) + '\n' for row in cases)
        (output / 'native-input.txt').write_text(tape)
        source = packet_dir / source
        binaries = CORE / '.lake/build/bin'
        run('check', [binaries / 'vive', 'check', source])
        reference_expected = [row['reference_expected'] for row in cases]
        native_rows = [row['expected'] if events is None else native_expected(row, events) for row in cases]
        reference = run('reference', [lake, 'env', 'lean', '--run', ROOT / packet['reference'], '--',
                                      source, '--entry', 'run', *arguments])
        report['reference'] = check_rows(reference, cases, reference_expected, 'Reference')
        unit = run('native-export', [binaries / 'nativeC', 'export', source, 'run', symbol])
        (output / 'unit.c').write_text(unit)
        observer = output / 'observer.c'
        observer.write_text(observer_source(symbol, len(cases[0]['inputs'])))
        profiles = {'O0': ['-O0'], 'O2': ['-O2'],
                    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined',
                                  '-fno-sanitize-recover=all', '-fno-omit-frame-pointer',
                                  '-fno-pie', '-no-pie']}
        for profile, flags in profiles.items():
            binary = output / profile
            run(f'{profile}-build', [cc, '-std=c11', *flags,
                '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration',
                '-I', CORE / 'runtime', observer, '-o', binary])
            observed = run(profile, [binary], tape)
            report['native'] += check_rows(observed, cases, native_rows, profile)
        report['status'] = 'passed'
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        save()
        print(json.dumps({key: report[key] for key in ('status', 'reference', 'native')}))
