#!/usr/bin/env python3
"""Replay frozen pattern-binding literals through Surface, Core and native C."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
OWNED = ROOT / '.local/object-model-research/pattern-bindings'
SETUP_FREEZE = '2aac05779dd66213bb6ae9e6c57740ab709630ed'
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

DEPENDENCIES = ['core', 'surface/compiler', 'surface/tools', 'surface/vive',
                'surface/tests/pattern-bindings', 'surface/tests/results/Reference.lean',
                'surface/tests/cross_layer/processes.py']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*arguments):
    p = run_process(['git', *arguments], cwd=ROOT, timeout=30)
    require(p.returncode == 0 and not p.stderr, 'Git guard failed: ' + p.stderr)
    return p.stdout


def validate_observation(row):
    require(type(row) is dict and set(row) == {'inputs','ok','words','fault'}, 'wrong observation keys')
    require(type(row['ok']) is bool and row['fault'] is None, 'wrong status or fault projection')
    for key in ('inputs','words'):
        require(type(row[key]) is list and all(type(n) is int and 0 <= n < 2**64 for n in row[key]),
                'observation words must be unsigned integers, never Boolean/float')
    require(len(row['inputs']) == 8 and len(row['words']) == int(row['ok']), 'wrong observed arity')
    return row


def observations(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field')
            result[key] = value
        return result
    return [validate_observation(json.loads(line, object_pairs_hook=unique)) for line in raw.splitlines()]


def active_consumers(path):
    result = []
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit():
            continue
        try:
            argv = (proc / 'cmdline').read_bytes().split(b'\0')
            if (proc / 'exe').resolve() == path or os.fsencode(path) in argv:
                result.append(int(proc.name))
        except (OSError, RuntimeError):
            pass
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-built-from', required=True)
    parser.add_argument('--freeze', required=True, help='reviewed preimplementation contract commit')
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    out = args.artifacts.resolve()
    require(out.is_relative_to(OWNED) and out != OWNED, 'use a fresh owned private run directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(format='surface-pattern-bindings-replay-1', status='running', commands=[],
                  guards=[], units=[], admission=[], cleanup=[], source_revision=None,
                  core_tools_built_from=args.core_built_from, freeze_revision=args.freeze,
                  limits=['Finite scalar literals; neither whole-language correctness nor native refinement.',
                          'No produced-provider guard, observable call-count, owner runtime or failure-scope composition qualification.',
                          'No token-efficiency, compilation-speed or deployment-size measurement.',
                          'Native fault:null is an observation projection, not a native Fault diagnostic.'])
    binaries = []

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'report.json')

    def guard(label):
        state = dict(label=label, revision=git('rev-parse', 'HEAD').strip(),
                     dirty=git('status', '--porcelain', '--', *DEPENDENCIES))
        report['guards'].append(state)
        require(state['revision'] == report['source_revision'] and state['dirty'] == '',
                'guarded source or HEAD changed during replay')
        save()

    def run(label, argv, cwd=CORE, expected_exit=0):
        guard(label + '-before')
        started = time.monotonic()
        row = dict(label=label, argv=[str(a) for a in argv], cwd=str(cwd), outcome='attempted')
        report['commands'].append(row)
        save()
        try:
            p = run_process(argv, cwd=cwd, env=env, timeout=180)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=getattr(error, 'stdout', '') or '',
                       stderr=getattr(error, 'stderr', '') or '', elapsed_seconds=time.monotonic()-started)
            save()
            raise
        row.update(outcome='completed', returncode=p.returncode, stdout=p.stdout, stderr=p.stderr,
                   elapsed_seconds=time.monotonic() - started)
        save()
        guard(label + '-after')
        require(p.returncode == expected_exit, label + ' failed: ' + p.stderr[-3000:])
        if expected_exit:
            require(not p.stdout, 'source refusal unexpectedly published stdout')
        return p.stderr if expected_exit else p.stdout

    save()
    try:
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        require(re.fullmatch('[0-9a-f]{40}', args.core_built_from) and re.fullmatch('[0-9a-f]{40}', args.freeze),
                'use complete immutable Git revisions')
        require(git('diff', args.core_built_from, report['source_revision'], '--', 'core') == '',
                'Core sources differ from the declared actual tool build')
        for name in ('program.vive', 'cases.json', 'rejections.json', 'CONTRACT.md'):
            path = (HERE / name).relative_to(ROOT).as_posix()
            require(git('show', args.freeze + ':' + path) == (HERE / name).read_text(),
                    'changed frozen contract: ' + name)
        setup_path = (HERE / 'setup-corrections.json').relative_to(ROOT).as_posix()
        require(git('show', SETUP_FREEZE + ':' + setup_path) == (HERE / 'setup-corrections.json').read_text(),
                'changed frozen resource setup corrections')
        report['setup_corrections_revision'] = SETUP_FREEZE
        guard('initial')
        lake = args.lake.absolute()
        cc = shutil.which(args.cc)
        require(lake.is_file() and cc is not None, 'pinned Lake and native C compiler are required')
        env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ.get('PATH', '')}
        for name in ('vive', 'nativeC', 'declarations'):
            require((CORE / '.lake/build/bin' / name).is_file(), 'build required Core tools first')
        report['compiler'] = run('compiler-version', [cc, '--version'])
        report['lake'] = run('lake-version', [lake, '--version'])
        packet = json.loads((HERE / 'cases.json').read_text())
        cases = packet['cases']
        require(cases and len({c['id'] for c in cases}) == len(cases), 'empty or duplicate literal cases')
        require(all(len(c['inputs']) == 8 and all(type(n) is int and 0 <= n < 2**64 for n in c['inputs'])
                    for c in cases), 'cases must contain eight unsigned transport words')
        report['cases'] = cases
        report['packet'] = packet
        rejection_packet = json.loads((HERE / 'rejections.json').read_text())
        corrections = {c['id']:c for c in json.loads((HERE / 'setup-corrections.json').read_text())['corrections']}
        report['setup_corrections'] = corrections
        admission_cases = [(c, 'refusal') for c in rejection_packet['cases']]
        admission_cases += [(c, 'admission-only') for c in packet['admission_controls']]
        for case, role in admission_cases:
            effective = corrections.get(case['id'], case)
            source = out / ('source-' + case['id'] + '.vive')
            source.write_text(effective['source'])
            argv = [sys.executable, ROOT / 'surface/vive', 'check', source]
            if effective.get('provider_fixture'):
                argv += ['--core-library', ROOT / effective['provider_fixture'], '--core-query', 'compiled', '--lake', lake]
            expected_exit = 2 if role == 'refusal' else 0
            observed = json.loads(run('source-' + case['id'], argv, expected_exit=expected_exit))
            if role == 'refusal':
                require(observed['status'] == 'rejected' and observed['diagnostic']['code'] == case['expected']['code'],
                        'wrong Source refusal: ' + case['id'])
            else:
                require(observed['status'] == 'checked' and observed['core_admission'] == 'not-run',
                        'wrong Source admission: ' + case['id'])
            report['admission'].append(dict(id=case['id'], role=role, source=effective['source'],
                                             expected=case['expected'], observed=observed))
            save()
        inputs = [','.join(map(str, c['inputs'])) for c in cases]
        for case in cases:
            require(set(case['expected']) == {'ok','words','fault'}, 'wrong frozen expected shape')
        wanted = [dict(inputs=c['inputs'], **c['expected']) for c in cases]
        for row in wanted: validate_observation(row)
        for strategy in ('inline', 'shared'):
            for role, field in (('candidate', 'entry'), ('explicit-match', 'control_entry')):
                entries = {c[field] for c in cases}
                require(len(entries) == 1, 'this bounded replay expects one dispatcher per treatment')
                entry = entries.pop()
                label = strategy + '-' + role
                generated = out / (label + '.vive')
                mapping = out / (label + '.map.json')
                run(label + '-emit', [sys.executable, ROOT / 'surface/vive', 'emit-core-export',
                    HERE / 'program.vive', '--entry', entry, '--calls', strategy,
                    '--output', generated, '--map', mapping])
                require(generated.is_file() and mapping.is_file(), 'missing real emitted artifacts')
                run(label + '-admit', [CORE / '.lake/build/bin/vive', 'check', generated])
                snapshot = json.loads(run(label + '-snapshot',
                    [CORE / '.lake/build/bin/declarations', '--snapshot', generated]))
                procedures = [p for p in snapshot['interface']['procedures'] if p['name'] == 'surface_export']
                require(len(procedures) == 1, 'expected exactly one callable export')
                formals = procedures[0]['formals']
                require(len(formals) == 9 and all(f['ty'] == {'kind':'word'} for f in formals),
                        'export must have eight word inputs and one word result')
                require(all((f['entry'],f['ok'],f['err']) == (True,True,True) for f in formals[:8])
                        and (formals[-1]['entry'],formals[-1]['ok'],formals[-1]['err']) == (False,True,False),
                        'export occupancy masks differ from the frozen callable contract')
                raw = run(label + '-reference', [lake, 'env', 'lean', '--run',
                    HERE.parent / 'results/Reference.lean', generated, 'surface_export', *inputs])
                observed = observations(raw)
                require(observed == wanted, label + ' Reference differs from frozen literals')
                unit = dict(strategy=strategy, role=role, entry=entry,
                            generated=generated.read_text(), mapping=json.loads(mapping.read_text()),
                            snapshot=snapshot, reference=observed, native={})
                report['units'].append(unit)
                c_source = out / (label + '.c')
                c_source.write_text(run(label + '-nativeC', [CORE / '.lake/build/bin/nativeC',
                                      'export', generated, 'surface_export', 'vive_result']))
                for profile, flags in [('O0', ['-O0']), ('O2', ['-O2'])]:
                    binary = out / (label + '-' + profile)
                    binaries.append(binary)
                    run(label + '-' + profile + '-build', [cc, '-std=c11', *flags,
                        '-I', CORE / 'runtime', '-include', HERE / 'observer.h',
                        c_source, HERE / 'observer.c', '-o', binary])
                    raw = run(label + '-' + profile, [binary, *inputs])
                    observed = observations(raw)
                    require(observed == wanted, label + ' ' + profile + ' differs from frozen literals')
                    unit['native'][profile] = observed
                    save()
        report['coverage'] = dict(literal_cases=len(cases), units=len(report['units']),
                                  Reference=4*len(cases), native=8*len(cases), builds=len(binaries),
                                  source_refusals=len(rejection_packet['cases']),
                                  admission_only=len(packet['admission_controls']))
        guard('final')
        report['status'] = 'validated-awaiting-cleanup'
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error))
        save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print(str(error), file=sys.stderr)
        return 1
    finally:
        try:
            for path in binaries:
                if path.exists():
                    info = path.lstat()
                    require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(),
                            'refuse cleanup of an unexpected output')
                    consumers = active_consumers(path)
                    require(not consumers, 'owned output remains active; retained: ' + str(consumers))
                    path.unlink()
                    report['cleanup'].append(dict(path=str(path), bytes=info.st_size,
                                                  allocated_bytes=info.st_blocks*512, active_consumers=consumers,
                                                  absent=not path.exists()))
            if report['status'] == 'validated-awaiting-cleanup':
                require(len(report['cleanup']) == 8 and all(not path.exists() for path in binaries),
                        'incomplete binary retirement')
                report['status'] = 'passed-frozen-scalar-pattern-bindings'
        except BaseException as cleanup_error:
            report.update(status='failed', cleanup_error=type(cleanup_error).__name__ + ': ' + str(cleanup_error))
            raise
        finally:
            save()
    print('PASS: frozen scalar cases through Surface, Core Reference and native O0/O2; binaries retired.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
