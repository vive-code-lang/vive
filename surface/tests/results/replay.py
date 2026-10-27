#!/usr/bin/env python3
"""Replay independent Surface Result cases through actual Core and native tools."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import oracle
import forwarding_oracle
import matching_oracle
import local_oracle

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def observation(case):
    expected = case['expected']
    return {'inputs': case['inputs'], 'ok': expected['status'] == 'returned',
            'words': expected.get('words', []), 'fault': None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', shutil.which('cc')))
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    parser.add_argument('--suite', choices=('returned', 'forwarded', 'matched', 'locals'), default='returned')
    parser.add_argument('--holdouts-only', action='store_true', help='Run the separate postimplementation local holdouts')
    args = parser.parse_args()
    suite = {'returned': oracle, 'forwarded': forwarding_oracle, 'matched': matching_oracle, 'locals': local_oracle}[args.suite]
    source_path = HERE / (args.suite + '.vive')
    report = {'status': 'running', 'passed': False, 'suite': args.suite,
              'generated_from_surface': True, 'runs': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    def run(label, argv):
        result = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                                capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        if result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-2000:]}')
        return result.stdout

    def emit(label, source, entry, strategy):
        generated = out / (label + '.vive')
        run(label + '-surface', [sys.executable, ROOT / 'surface/vive', 'emit-core-export',
            source, '--entry', entry, '--calls', strategy, '--output', generated,
            '--map', out / (label + '.map.json')])
        run(label + '-admission', [CORE / '.lake/build/bin/vive', 'check', generated])
        return generated

    def native(label, generated, arity, flags):
        c = out / (label + '.c')
        c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                                           generated, 'surface_export', 'vive_result']))
        binary = out / label
        run(label + '-compile', [cc, '-std=c11', *flags, '-DINPUT_COUNT=' + str(arity),
                                '-I', CORE / 'runtime', c, HERE / 'adapter.c', '-o', binary])
        return binary

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc = shutil.which(args.cc) if args.cc else None
        lake = shutil.which(args.lake) if args.lake else None
        if not cc or not lake:
            raise RuntimeError('Pinned Lake and a C compiler are required; missing stages fail')
        # Commands run from Core, so resolve caller-relative tool paths first.
        cc, lake = str(Path(cc).resolve()), str(Path(lake).resolve())
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}
        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD']).strip(),
                      compiler=run('compiler', [cc, '--version']).splitlines()[0],
                      lake=run('lake-version', [lake, '--version']).strip(),
                      oracle_freeze_commit={'returned': '5358380', 'forwarded': '214d826', 'matched': 'ac5355c', 'locals': '8bcdd07'}[args.suite], source_paths=[
                          'surface/compiler/', 'surface/tests/results/',
                          'core/Vive/Values/Run.lean', 'core/Vive/Values/Native.lean'])
        if args.holdouts_only:
            if args.suite != 'locals':
                raise RuntimeError('--holdouts-only requires --suite locals')
            holdouts = json.loads((HERE / 'local_holdouts.json').read_text())
            cases = holdouts['cases']
            report['oracle_provenance'] = holdouts['provenance']
            report['oracle_freeze_commit'] = None
            source_path = HERE / 'local_holdouts.vive'
            entries = sorted({c['entry'] for c in cases})
        else:
            cases = suite.corpus(); entries = suite.ENTRIES
        report['cases'] = cases
        profiles = {'O0': ['-O0'], 'O2': ['-O2'],
                    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        report['profiles'] = profiles
        for strategy in ('inline', 'shared'):
            for entry in entries:
                label = strategy + '-' + entry
                selected = [case for case in cases if case['entry'] == entry]
                inputs = [','.join(str(n) for n in case['inputs']) or '-' for case in selected]
                wanted = [observation(case) for case in selected]
                generated = emit(label, source_path, entry, strategy)
                reference = run(label + '-reference', [lake, 'env', 'lean', '--run',
                    HERE / 'Reference.lean', generated, 'surface_export', *inputs])
                rows = [json.loads(line) for line in reference.splitlines()]
                assert rows == wanted, (label, 'reference', rows, wanted)
                record = {'strategy': strategy, 'entry': entry, 'reference': rows, 'native': {}}
                for profile, flags in profiles.items():
                    binary = native(label + '-' + profile, generated, len(selected[0]['inputs']), flags)
                    observed = [json.loads(line) for line in run(label + '-' + profile + '-run', [binary, *inputs]).splitlines()]
                    assert observed == wanted, (label, profile, observed, wanted)
                    record['native'][profile] = observed
                report['runs'].append(record); save()
        if args.holdouts_only:
            report.update(status='passed', passed=True, limitations=[
                'Postimplementation literal holdouts, separate from the frozen main corpus.',
                'No resource payloads, generated cleanup or production ABI claim.'])
            save()
            print(f'PASS: {len(cases)} holdouts x 2 strategies; reference and all native profiles')
            return
        # Deliberately wrong generated tag: payload and ordinary return survive.
        source = (out / 'inline-route.vive').read_text()
        assert 'set v0 0' in source
        mutant = out / 'wrong-tag.vive'
        mutant.write_text(re.sub(r'\bset v0 \S+', 'set v0 1', source))
        run('mutant-admission', [CORE / '.lake/build/bin/vive', 'check', mutant])
        binary = native('mutant', mutant, 1, ['-O2'])
        observed = json.loads(run('mutant-run', [binary, '1']))
        assert observed == {'inputs': [1], 'ok': True, 'words': [1, 1], 'fault': None}
        assert observed != observation(next(c for c in cases if c['entry'] == 'route' and c['inputs'] == [1]))
        report['mutation'] = {'admitted': True, 'wrong_tag_detected': True, 'observed': observed}
        # A Surface body edit must reach native output without changing its API.
        edited = out / 'edited.vive'
        edited.write_text(source_path.read_text().replace('return Ok(n);', 'return Ok(n + 1);'))
        generated = emit('edit', edited, 'route', 'inline')
        binary = native('edit', generated, 1, ['-O2'])
        observed = json.loads(run('edit-run', [binary, '1']))
        assert observed == {'inputs': [1], 'ok': True, 'words': [0, 2], 'fault': None}
        report['source_edit'] = {'observed': observed, 'changed_payload_detected': True}
        if args.suite == 'locals':
            # Independent expectations must detect lost copy/snapshot semantics
            # and zero-as-success bugs in otherwise admitted source programs.
            mutants = [
                ('lost-copy', 'copied', 'original = Err(2);\n    return saved;',
                 'original = Err(2);\n    return original;', 7),
                ('lost-arm-snapshot', 'arm_snapshot', 'r = Ok(0); return Ok(value);',
                 'r = Ok(0); return r;', 7),
                ('zero-as-success', 'route', 'if n == 0 { return Err(0); }',
                 'if n == 0 { return Ok(0); }', 0),
            ]
            report['local_mutations'] = []
            for label, entry, old, new, n in mutants:
                original = source_path.read_text()
                assert original.count(old) == 1
                changed = out / (label + '-source.vive')
                changed.write_text(original.replace(old, new))
                generated = emit(label, changed, entry, 'inline')
                binary = native(label, generated, 1, ['-O2'])
                observed = json.loads(run(label + '-run', [binary, str(n)]))
                wanted = observation(next(c for c in cases if c['entry'] == entry and c['inputs'] == [n]))
                assert observed['ok'] and observed != wanted, (label, observed, wanted)
                report['local_mutations'].append({'name': label, 'admitted': True,
                                                 'detected': True, 'observed': observed})
        if args.suite in ('matched', 'locals'):
            # Exercise the separate standalone System route, using its existing
            # independent output decoder and native compilation harness.
            sys.path.insert(0, str(HERE.parent))
            from integration import execute_core
            report['standalone'] = []
            bins = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
            for i, case in enumerate(suite.scalar_corpus()):
                directory = out / f'scalar-{i}'; directory.mkdir()
                generated = directory / 'generated.vive'
                run(f'scalar-{i}-emit', [sys.executable, ROOT / 'surface/vive', 'emit-core', source_path,
                    '--entry', 'scalar', '--inputs', json.dumps(case['inputs']), '--output', generated])
                outputs, _, _ = execute_core(generated, directory, cc, bins)
                assert all(value == case['expected'] for value in outputs.values()), (case, outputs)
                report['standalone'].append({**case, 'observed': outputs}); save()
        report.update(status='passed', passed=True, limitations=[
            'Finite scalar-payload Results, local composition, direct forwarding and exhaustive matching only; no general sums, Result parameters, propagation or resources.',
            'Core private err transports a Surface trap; actual machine/native faults are not injected.',
            'Caller supplies distinct aligned writable output pointers; neither is modified on trap.',
            'C rendering/compiler remain trusted; this is no refinement theorem or production ABI freeze.',
            'No token-efficiency, deployment-size or application-parity claim.'])
        save()
        print(f'PASS: {len(cases)} inputs x 2 strategies; {len(cases)*2} reference and {len(cases)*6} native observations')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error); return 1


if __name__ == '__main__':
    raise SystemExit(main())
