#!/usr/bin/env python3
"""Replay the frozen synchronous policy; this is not Surface-generated cleanup."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from exit_policy_model import source as model_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
PROVIDER = HERE / 'exit-policy-foreign.vive'
FLOWS = {'early-ok': 0, 'early-err': 1, 'guard-before-open': 2,
         'guard-after-open': 3, 'read-then-guard': 4}
TAGS = {'Ok': 0, 'Operation': 1, 'Cleanup': 2, 'Both': 3, 'Open': 4}


def inputs(case):
    return [FLOWS[case['flow']], case['value']]


def controls(case):
    result = []
    for key in ('open', 'read', 'close'):
        value = case[key]
        result.extend([int('err' in value), next(iter(value.values())) or 0])
    return result


def reference_expected(case):
    """Encode literal expected results, without executing a cleanup algorithm."""
    e = case['expected']
    words = []
    if e['status'] == 'returned':
        tag = TAGS[e['variant']]
        if e['variant'] == 'Both':
            words = [tag, e['primary'], e['secondary']]
        else:
            words = [tag, e['value'] if tag == 0 else e['error'], 0]
    return {'inputs': inputs(case), 'ok': e['status'] == 'returned',
            'words': words, 'fault': None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'generated_from_surface': False,
              'oracle_freeze_commit': 'ee586cc', 'reference': [], 'native': {},
              'rejections': [], 'mutations': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n')
        temp.replace(args.report)

    def run(label, argv, reject=False):
        result = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                                capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        if reject:
            assert result.returncode != 0, (label, 'unexpected acceptance')
            return result
        if result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-1600:]}')
        return result

    def emit(label, source):
        c = out / (label + '.c')
        c.write_text(run(label + '-emit', [native, 'export', source, 'exit_policy',
                    'vive_exit_policy', '--trust-foreign-module', PROVIDER]).stdout)
        return c

    def compile_c(label, c, flags):
        binary = out / label
        run(label + '-compile', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                                c, HERE / 'exit-policy-adapter.c', '-o', binary])
        return binary

    def observe(binary, case, label):
        return json.loads(run(label, [binary, *inputs(case), *controls(case)]).stdout)

    save()
    try:
        out = args.artifacts.resolve()
        out.mkdir(parents=True, exist_ok=False)
        cc = shutil.which(args.cc) if args.cc else None
        lake = shutil.which(args.lake) if args.lake else None
        if not cc or not lake:
            raise RuntimeError('Core pinned Lake and a C compiler are required; no skipped stages')
        cc, lake = str(Path(cc).resolve()), str(Path(lake).resolve())
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}
        checker, native = (CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC'))
        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD']).stdout.strip(),
                      compiler=run('cc', [cc, '--version']).stdout.splitlines()[0],
                      lake=run('lake', [lake, '--version']).stdout.strip(),
                      source_paths=['surface/tests/resources/', 'core/Vive/Core/'])
        corpus = json.loads((HERE / 'exit-policy.json').read_text())
        cases = corpus['cases']
        source = HERE / 'exit-policy.vive'
        run('admission', [checker, 'check', source])
        for grant in (None, source):
            label = 'no-host-grant' if grant is None else 'wrong-host-grant'
            argv = [native, 'export', source, 'exit_policy', 'vive_exit_policy']
            if grant:
                argv += ['--trust-foreign-module', grant]
            refusal = run(label, argv, reject=True)
            assert not refusal.stdout and 'requires host trust for declaring module' in refusal.stderr
            report['rejections'].append({'id': label, 'diagnostic': 'requires host trust for declaring module'})
        refusal = run('foreign-reference', [lake, 'env', 'lean', '--run',
                      HERE.parent / 'results/Reference.lean', source, 'exit_policy', '0,5'], reject=True)
        assert 'foreign' in refusal.stderr
        report['rejections'].append({'id': 'foreign-reference', 'diagnostic': 'trusted foreign execution refused'})

        original = source.read_text()
        for case in cases:
            directory = out / ('model-' + case['id'])
            directory.mkdir()
            (directory / 'provider.vive').write_text(model_source(case))
            client = directory / 'client.vive'
            client.write_text(original.replace('exit-policy-foreign.vive', 'provider.vive'))
            raw = run('model-' + case['id'], [lake, 'env', 'lean', '--run',
                      HERE.parent / 'results/Reference.lean', client, 'exit_policy',
                      ','.join(map(str, inputs(case)))])
            observed = json.loads(raw.stdout)
            assert observed == reference_expected(case), (case['id'], observed, reference_expected(case))
            report['reference'].append({'id': case['id'], 'observed': observed})
        save()

        c = emit('policy', source)
        for profile, flags in {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized':
                ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}.items():
            binary = compile_c(profile, c, flags)
            observations = []
            for case in cases:
                actual = observe(binary, case, profile + '-' + case['id'])
                assert actual == case['expected'], (profile, case['id'], actual, case['expected'])
                observations.append({'id': case['id'], 'observed': actual})
            report['native'][profile] = observations
            save()

        relocated = original.replace('exit-policy-foreign.vive', os.path.relpath(PROVIDER, out))
        conflict = "different ownership states for 'resource'"
        rejected = {
            'abandon-after-error': (relocated.replace(
                'call finish_resource resource cleanup -> operation_error both_errors', 'jump trap'), conflict),
            'abandon-after-trap': (relocated.replace(
                'call finish_resource resource cleanup -> trap trap', 'jump trap'), conflict),
        }
        for label in ('success', 'both_errors'):
            rejected['retry-after-' + label] = (relocated.replace('\n' + label + ':\n',
                '\n' + label + ':\n  drop cleanup\n  call finish_resource resource cleanup -> retried retried\nretried:\n'),
                'not definitely live')
        rejected['unpack-private-resource'] = (
            f'import "{os.path.relpath(PROVIDER, out)}" (ExitResource)\n'
            'proc invalid in resource:ExitResource ok - err -\n'
            '  locals handle:word\n  unpack resource handle\n  return ok\nend\n', 'private')
        cursor = CORE / 'examples/resource/cursor.vive'
        rejected['abandon-retained-refusal'] = (
            f'import "{os.path.relpath(cursor, out)}" (Cursor, cursor_try_destroy)\n'
            'proc invalid in cursor:Cursor ok - err -\n'
            '  call cursor_try_destroy cursor -> done refused\ndone:\n  return ok\nrefused:\n  return err\nend\n',
            'must be vacant')
        for label, (text, diagnostic) in rejected.items():
            path = out / (label + '.vive')
            path.write_text(text)
            result = run(label, [checker, 'check', path], reject=True)
            assert diagnostic in result.stderr, (label, result.stderr)
            report['rejections'].append({'id': label, 'diagnostic': diagnostic})

        mutations = {
            'publish-early-value': (relocated.replace('cleanup_error:\n  set tag 2\n  set primary cleanup',
                'cleanup_error:\n  set tag 0\n  set primary operation'), 'early-value-close-zero-error'),
            'lose-cleanup-error': (relocated.replace('set secondary cleanup', 'set secondary 0'), 'early-two-errors'),
            'swap-errors': (relocated.replace('both_errors:\n  set tag 3\n  set primary operation\n  set secondary cleanup',
                'both_errors:\n  set tag 3\n  set primary cleanup\n  set secondary operation'), 'early-two-errors'),
            'zero-as-success': (relocated.replace('early_error:\n  set operation value\n  jump work_error',
                'early_error:\n  set operation value\n  eq operation 0 -> work_value work_error'), 'early-error-zero'),
            'read-on-early-return': (relocated.replace('early_value:\n  set operation value',
                'early_value:\n  drop operation\n  call read_resource resource operation -> early_read early_read\nearly_read:\n  set operation value'), 'early-value'),
            'trap-becomes-ordinary': (relocated.replace('call finish_resource resource cleanup -> trap trap',
                'call finish_resource resource cleanup -> cleanup_error cleanup_error'), 'trap-with-close-error'),
        }
        for label, (text, case_id) in mutations.items():
            path = out / (label + '.vive')
            path.write_text(text)
            run(label + '-admission', [checker, 'check', path])
            binary = compile_c(label, emit(label, path), ['-O2'])
            case = next(case for case in cases if case['id'] == case_id)
            observed = observe(binary, case, label + '-run')
            assert observed != case['expected'], (label, 'mutation was not detected')
            report['mutations'].append({'id': label, 'case': case_id, 'admitted': True,
                'detected': True, 'observed': observed, 'expected': case['expected']})
        report.update(status='passed', passed=True, limitations=[
            'Hand-authored Core control, not generated Surface cleanup or imported-resource support.',
            'The checked provider is a finite input script; it checks outcomes/custody, not external events.',
            'Native event observations use real stdio files and injected errors; no particular OS failure is claimed.',
            'The trusted native adapter must actually perform and truthfully report its external actions.',
            'Private Core err models a synchronous Surface trap; actual Core/native faults, process death and async cancellation are excluded.',
            'Single acquired owner and consuming finalizer only; nested/refusal/resource-family controls remain separate.',
            'C rendering, compiler and runtime remain trusted; finite observations are not a general cleanup proof.'
        ])
        save()
        print(f'PASS: {len(cases)} reference, {len(cases)*3} native, '
              f'{len(report["rejections"])} rejections, {len(mutations)} detected mutations')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error))
        save()
        print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
