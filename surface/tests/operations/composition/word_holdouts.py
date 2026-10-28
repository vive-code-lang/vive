#!/usr/bin/env python3
"""Observe full-width words through internal branch plans; no Surface admission."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
SPLIT = HERE.parent / 'split'


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions; do not use optimized Python')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--ordering', action='store_true', help='use the frozen multi-word positional receiver')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    git = lambda *argv: subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()
    tools = git('rev-parse', args.core_tools_built_from)
    subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT,
                   check=True, capture_output=True)
    paths = ['surface/compiler', 'surface/tools', 'surface/vive', 'surface/tests/operations',
             'surface/tests/results/Reference.lean', 'core']
    state = lambda: dict(revision=git('rev-parse', 'HEAD'),
                         changes=git('status', '--porcelain', '--', *paths).splitlines())
    report = dict(status='running', kind=('internal branch-plan positional result order' if args.ordering
                                         else 'internal branch-plan raw Core words'),
                  source=state(), core_tools_built_from=tools, commands=[], observations={})
    if report['source']['changes']:
        raise SystemExit('commit relevant source before qualification')
    corpus = json.loads((HERE / ('ordering.json' if args.ordering else 'words.json')).read_text())
    cases = corpus['cases']
    allocation = json.loads((SPLIT / 'cases.json').read_text())

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        os.replace(temporary, out / 'report.json')

    def run(label, argv):
        command = list(map(str, argv))
        result = subprocess.run(command, cwd=CORE, text=True, capture_output=True, timeout=180)
        for suffix in ('stdout', 'stderr'):
            (out / (label + '.' + suffix)).write_text(getattr(result, suffix))
        normalize = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        receipt = dict(label=label, argv=[normalize(s) for s in command], exit_code=result.returncode,
                       stdout=normalize(result.stdout), stderr=normalize(result.stderr))
        if label.endswith('-export'):
            receipt.update(stdout='Generated C remains outside Git.', stdout_bytes=len(result.stdout.encode()))
        report['commands'].append(receipt); save()
        assert result.returncode == 0 and not result.stderr, (label, result.returncode, result.stderr)
        return result.stdout

    save()
    try:
        sys.path.insert(0, str(ROOT / 'surface'))
        from compiler.core_calls import CoreLibrary
        from compiler.operation_calls import project
        from compiler.operation_literals import specialize
        from compiler.operation_branches import derive, emit_private
        provider = CORE / 'bench/resource/owned-read/protocol.vive'
        interface = json.loads(run('provider-query', [ROOT / 'surface/vive', 'core-api', provider,
            '--core-query', 'compiled', '--lake', lake]))
        operation = project(CoreLibrary(provider, interface), 'target_first')
        arms = corpus['positive'] if args.ordering else json.loads((HERE / 'plan-cases.json').read_text())['positive']['arms']
        clang = shutil.which('clang')
        assert clang, 'Clang is required'
        run('clang-version', [clang, '--version'])
        profiles = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': ['-O1', '-g',
            '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}
        for case in cases:
            name = case['id']; directory = out / name; directory.mkdir()
            body = deepcopy(arms)
            if args.ordering: body['ok'][-1] = {'return': case['return']}
            plan = derive(specialize(operation, {'value': case['literal']}), body)
            client = 'import protocol.vive\n' + emit_private(plan, 'finish')
            forward = HERE / ('ordering-forward.vive.inc' if args.ordering else 'forward.vive.inc')
            (directory / 'client.vive').write_text(client + forward.read_text())
            source = directory / 'protocol.vive'
            source.write_text(provider.read_text() + '\n' + (HERE / 'driver.vive.inc').read_text())
            run(name + '-check', [CORE / '.lake/build/bin/vive', 'check', source])
            raw = run(name + '-reference', [lake, 'env', 'lean', '--run',
                ROOT / 'surface/tests/results/Reference.lean', source, 'fixture_observe',
                ','.join(map(str, case['inputs']))])
            observed = json.loads(raw)
            assert observed == dict(inputs=case['inputs'], ok=True, fault=None, words=case['words']), observed
            report['observations'][name + '-reference'] = observed
            (directory / 'generated.c').write_text(run(name + '-export',
                [CORE / '.lake/build/bin/nativeC', 'export', source, 'fixture_observe', 'vive_split_observe']))
            for profile, flags in profiles.items():
                label = name + '-' + profile; binary = directory / (profile + '.bin')
                run(label + '-cc', [clang, '-std=c11', *flags, '-I', CORE / 'runtime', '-I', directory,
                    SPLIT / 'observer.c', '-o', binary])
                for denied in (0, 1):
                    key = label + '-' + str(denied)
                    observed = json.loads(run(key, [binary, *case['inputs'], denied]))
                    expected = allocation['allocation_denied'] if denied else dict(
                        ok=True, words=case['words'], **allocation['allocation_allowed'])
                    assert observed == expected, (key, observed, expected)
                    report['observations'][key] = observed
        report['source_after'] = state()
        assert report['source_after'] == report['source'], 'source changed during qualification'
        report.update(status='passed', reference_observations=len(cases), native_observations=len(cases)*6,
            limits='Finite raw Core-word transport only; no Surface numeric widening, source-body admission or performance claim.')
        save()
        print(f'PASS: {report["kind"]}; {len(cases)} Reference and {len(cases)*6} native/allocation observations')
    except Exception as error:
        report.update(status='failed', error=repr(error)); save()
        raise


if __name__ == '__main__':
    main()
