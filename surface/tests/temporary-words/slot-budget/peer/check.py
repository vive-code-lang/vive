#!/usr/bin/env python3
"""Replay independent transition limits and older-owner histories through Core."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.fixtures.storage_replay import PEER_BUDGET, compiler_snapshot, emitter_command, replay_core


def literal_cases():
    ordinary, owners = [], []
    for line in (HERE / 'ordinary/expected.tsv').read_text().splitlines():
        if line.startswith('#') or not line.strip(): continue
        inputs, status, words = (s.strip() for s in line.split('|'))
        ordinary.append(dict(inputs=list(map(int, inputs.split())), ok=status == 'true',
                             words=list(map(int, words.split(','))) if words else [], fault=None))
    for line in (HERE / 'two-owner/histories.tsv').read_text().splitlines():
        if line.startswith('#') or not line.strip(): continue
        inputs, words, events = (s.strip() for s in line.split('|'))
        owners.append(dict(inputs=list(map(int, inputs.split())), words=list(map(int, words.split())),
                           events=events))
    assert len(ordinary) == 9 and len(owners) == 16
    return ordinary, owners


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--mode', choices=('normal', 'temporary', 'lazy', 'terminal'),
                        help='run one mode; default replays the original three-mode holdout')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); tools = ROOT / 'core/.lake/build/bin'
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, 'HEAD', '--', 'core'], cwd=ROOT, text=True)
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core',
        'surface/compiler', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    modes = (args.mode,) if args.mode else ('normal', 'temporary', 'lazy')
    report = dict(status='running', storage_compiler_revision=PEER_BUDGET, modes=list(modes), source_revision=pin, core_tools_built_from=built,
                  holdout_commit='1d750856', commands=[], emissions=[],
                  reference_observations=0, native_observations=0)

    def save():
        temp = out / 'report.tmp'
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(out / 'report.json')

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def run(label, argv, *, code=0, input=None, export=False):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT / 'core', input=input,
            text=True, capture_output=True, timeout=180,
            env={**os.environ, 'ASAN_OPTIONS':'detect_leaks=1', 'UBSAN_OPTIONS':'halt_on_error=1'})
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=result.returncode,
                   stderr=norm(result.stderr))
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if export else dict(stdout=norm(result.stdout)))
        if input is not None: row['stdin'] = input
        report['commands'].append(row); save()
        assert result.returncode == code, (label, result.stdout, result.stderr)
        if code == 0: assert not result.stderr, (label, result.stderr)
        return result.stdout if code == 0 else result.stderr

    try:
        with compiler_snapshot(HERE.parents[1] / 'emit.py', PEER_BUDGET) as historical:
            provider = HERE / 'provider.vive'
            interface = out / 'interface.json'
            interface.write_text(run('declarations', [tools / 'declarations', provider]))
            ordinary, owners = literal_cases()
            for case_name in ('retained-14', 'retained-15', 'retained-16', 'client', 'discarded'):
                sequential = case_name.startswith('retained-')
                source = HERE / (case_name + '.vive') if sequential else HERE / 'two-owner' / (case_name + '.vive')
                for strategy in ('inline', 'shared'):
                    for mode in modes:
                        label = f'{case_name}-{strategy}-{mode}'
                        directory = out / label; directory.mkdir()
                        target = directory / 'emitted.vive'; diagnostic = None
                        admitted = case_name != 'retained-16'
                        if mode == 'normal':
                            output = run(label + '-emit', [sys.executable, '-E', historical.parents[2] / 'vive', 'emit-core-export', source,
                                '--core-library', provider, '--core-query', 'compiled', '--lake', lake,
                                '--entry', 'run', '--calls', strategy, '--output', target], code=0 if admitted else 2)
                            if not admitted: diagnostic = json.loads(output)['diagnostic']
                        else:
                            argv = [source, '--provider', provider, '--interface', interface, '--output',
                                    target, '--entry', 'run', '--calls', strategy]
                            if mode == 'lazy':
                                argv.append('--lazy-locals')
                            if mode == 'terminal':
                                argv.append('--omit-scratch-drops')
                            output = run(label+'-emit', emitter_command(historical, argv), code=0 if admitted else 2)
                            if not admitted:
                                diagnostic = json.loads(output)['diagnostic']
                        row = dict(case=case_name, strategy=strategy, mode=mode, admitted=diagnostic is None)
                        assert row['admitted'] == admitted, (label, diagnostic)
                        if not admitted:
                            assert diagnostic['code'] == 'S_LIMIT' and diagnostic['message'] == 'generated slot budget exceeded'
                            row['diagnostic'] = diagnostic; report['emissions'].append(row); save(); continue
                        row['locals'] = len(next(s for s in target.read_text().splitlines()
                                                  if s.strip().startswith('locals ')).split()) - 1
                        if sequential: assert row['locals'] == {'retained-14':226, 'retained-15':242}[case_name]
                        report['emissions'].append(row); save()
                        target = replay_core(target)
                        run(label + '-admit', [tools / 'vive', 'check', target])
                        if sequential:
                            inputs = [','.join(map(str, c['inputs'])) for c in ordinary]
                            reference = run(label + '-reference', [lake, 'env', 'lean', '--run',
                                ROOT / 'surface/tests/results/Reference.lean', target, 'surface_export', *inputs])
                            assert [json.loads(s) for s in reference.splitlines()] == ordinary
                            report['reference_observations'] += len(ordinary)
                            symbol = 'vive_outcome'; host = HERE / 'ordinary/host.c'; stdin = None
                        else:
                            stdin = ''.join(' '.join(map(str, c['inputs'])) + '\n' for c in owners)
                            words = [list(c['words']) for c in owners]
                            if case_name == 'discarded':
                                for w in words:
                                    if w[:2] == [1, 1]: w[2] = 3
                            expected = [' '.join(map(str, w)) for w in words]
                            reference = run(label + '-reference', [lake, 'env', 'lean', '--run',
                                HERE / 'two-owner/Trace.lean', target], input=stdin)
                            assert reference.splitlines() == [w + ' 0 ' + c['events'] for w, c in zip(expected, owners)]
                            report['reference_observations'] += len(owners)
                            symbol = 'vive_result'; host = HERE / 'two-owner/host.c'; inputs = []
                        c = directory / 'generated.c'
                        c.write_text(run(label + '-export', [tools / 'nativeC', 'export', target,
                                                            'surface_export', symbol], export=True))
                        for profile, flags in {'O0':['-O0'], 'O2':['-O2'], 'sanitized':[
                            '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}.items():
                            binary = directory / profile
                            run(label + '-' + profile + '-build', ['clang-18', '-std=c11', *flags,
                                '-I', ROOT / 'core/runtime', c, host, '-o', binary])
                            actual = run(label + '-' + profile + '-run', [binary, *inputs], input=stdin)
                            if sequential: assert [json.loads(s) for s in actual.splitlines()] == ordinary
                            else: assert actual.splitlines() == expected
                            report['native_observations'] += len(ordinary if sequential else owners)
                        save()
            assert len(report['emissions']) == 10 * len(modes)
            assert report['reference_observations'] == 100 * len(modes) and report['native_observations'] == 300 * len(modes)
            report['status'] = 'passed'; save()
            print('PASS independent peer holdouts:', report['reference_observations'], 'Reference,', report['native_observations'], 'native')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
