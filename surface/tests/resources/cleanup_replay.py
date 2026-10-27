#!/usr/bin/env python3
"""Replay frozen cleanup policy against hand-authored Core, not Surface lowering."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def inputs(case):
    read, close = case['read'], case['close']
    return [int('err' in read), read.get('err', read.get('ok')),
            int('err' in close), close.get('err', 0)]


def expected_words(case):
    """Encode literal frozen observations; do not run a cleanup algorithm."""
    outcome = case['expected']
    variant = outcome['variant']
    tag = {'Ok': 0, 'Read': 1, 'Cleanup': 2, 'ReadAndCleanup': 3}[variant]
    if variant == 'ReadAndCleanup':
        payloads = [outcome['read_error'], outcome['cleanup_error']]
    else:
        payloads = [outcome['value'] if variant == 'Ok' else outcome['error'], 0]
    events = {'acquire': '1', 'read:ok': '2', 'read:err': '3', 'close:ok': '4', 'close:err': '5'}
    trace = int(''.join(events[':'.join(event.split(':')[:2])] for event in case['events']))
    return [tag, *payloads, trace, case['finalizations']]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'generated_from_surface': False,
              'provider': 'checked finite resource model; no OS or foreign execution',
              'oracle_freeze_commit': '214d826', 'reference': [], 'native': {},
              'rejections': [], 'mutations': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temporary = args.report.with_suffix('.json.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n'); temporary.replace(args.report)

    def command(label, argv, reject=False):
        run = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                             capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(run.stdout)
        (out / (label + '.stderr')).write_text(run.stderr)
        if reject:
            assert run.returncode != 0, (label, 'unexpected admission')
            return run.stdout + run.stderr
        if run.returncode:
            raise RuntimeError(f'{label}: exit {run.returncode}: {run.stderr[-2000:]}')
        return run.stdout

    def native(label, source, flags):
        c = out / (label + '.c')
        c.write_text(command(label + '-emit', [bins / 'nativeC', 'export', source, 'policy', 'vive_cleanup']))
        binary = out / label
        command(label + '-compile', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                                    c, HERE / 'cleanup-adapter.c', '-o', binary])
        return binary

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc = shutil.which(args.cc) if args.cc else None
        lake = shutil.which(args.lake) if args.lake else None
        if not cc or not lake:
            raise RuntimeError('Core pinned Lake and a C compiler are required; no skipped stages')
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}
        bins = CORE / '.lake/build/bin'
        source = HERE / 'cleanup-policy.vive'
        cases = json.loads((HERE / 'cleanup-policy.json').read_text())['cases']
        report.update(git_base=command('git', ['git', 'rev-parse', 'HEAD']).strip(),
                      compiler=command('cc', [cc, '--version']).splitlines()[0],
                      lake=command('lake', [lake, '--version']).strip())
        command('admission', [bins / 'vive', 'check', source])
        rows = command('reference', [lake, 'env', 'lean', '--run', HERE.parent / 'results/Reference.lean',
                       source, 'policy', *[','.join(map(str, inputs(case))) for case in cases]])
        for case, row in zip(cases, rows.splitlines(), strict=True):
            observed = json.loads(row)
            assert observed == {'inputs': inputs(case), 'ok': True, 'words': expected_words(case), 'fault': None}
            report['reference'].append({'id': case['id'], 'words': observed['words']})
        profiles = {'O0': ['-O0'], 'O2': ['-O2'],
                    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        for profile, flags in profiles.items():
            binary = native(profile, source, flags)
            observations = []
            for case in cases:
                words = json.loads(command(profile + '-' + case['id'], [binary, *inputs(case)]))
                assert words == expected_words(case), (profile, case['id'], words)
                observations.append({'id': case['id'], 'words': words})
            report['native'][profile] = observations; save()

        original = source.read_text()
        skip = original.replace('call finish_resource resource close_result trace closes -> read_failure both_failures',
                                'jump read_failure')
        rejected = {'skip-after-read-error': skip}
        for block in ('success', 'both_failures'):
            rejected['retry-after-' + block] = original.replace(
                'read_result:word close_result:word', 'read_result:word close_result:word retry_error:word').replace(
                '\n' + block + ':\n', '\n' + block + ':\n  call finish_resource resource retry_error trace closes -> retried retried\nretried:\n')
        for label, text in rejected.items():
            path = out / (label + '.vive'); path.write_text(text)
            diagnostic = command(label, [bins / 'vive', 'check', path], reject=True)
            # Verify the rejection is a custody diagnostic, not malformed syntax.
            assert 'resource' in diagnostic and ('live' in diagnostic or 'vacant' in diagnostic), diagnostic
            report['rejections'].append({'id': label, 'diagnostic': diagnostic.replace(str(out), '$ARTIFACTS').strip()})

        mutations = {
            'drop-cleanup-error': (original.replace('set secondary close_result', 'set secondary 0'), 'both-errors'),
            'swap-errors': (original.replace('both_failures:\n  set tag 3\n  set primary read_result\n  set secondary close_result',
                                           'both_failures:\n  set tag 3\n  set primary close_result\n  set secondary read_result'), 'changed-payloads'),
            'zero-as-success': (original.replace('eq rf 0 -> read_success read_error', 'eq rd 0 -> read_success read_error'), 'zero-read-error'),
            'wrong-close-count': (original.replace('add closes closes 1', 'add closes closes 2'), 'success'),
        }
        for label, (text, case_id) in mutations.items():
            path = out / (label + '.vive'); path.write_text(text)
            command(label + '-admission', [bins / 'vive', 'check', path])
            binary = native(label, path, ['-O2'])
            case = next(case for case in cases if case['id'] == case_id)
            observed = json.loads(command(label + '-run', [binary, *inputs(case)]))
            assert observed != expected_words(case), (label, 'mutation was not detected')
            report['mutations'].append({'id': label, 'case': case_id, 'admitted': True,
                                        'observed': observed, 'expected': expected_words(case), 'detected': True})
        report.update(status='passed', passed=True, limitations=[
            'Hand-authored Core client/provider; no generated Surface cleanup or Result matching.',
            'Trace records modeled outcome order and finalization count, not external OS events or every payload event.',
            'Resource fields are structural: raw unpacking can discharge custody without invoking this finalizer.',
            'No acquisition refusal, retained-owner retry, concurrency, native fault or arbitrary resource proof; prior fixtures remain separate.',
            'Development tagged-word control only; no production error representation or universal cleanup policy.',
            'C emission/compiler remain trusted; finite tests are not a refinement theorem.'
        ]); save()
        print(f'PASS: {len(cases)} reference, {len(cases)*3} native, {len(rejected)} custody rejections, {len(mutations)} detected mutations')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error); return 1


if __name__ == '__main__':
    raise SystemExit(main())
