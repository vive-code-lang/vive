#!/usr/bin/env python3
"""Run frozen propagation behavior through Surface, Core and native execution."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import oracle
from transport import caller

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def observed(case):
    result = case['expected']
    return {'inputs': case['inputs'], 'ok': result['status'] == 'returned',
            'words': result.get('words', []), 'fault': None}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--lake', required=True)
    p.add_argument('--cc', default='clang')
    args = p.parse_args()
    report = dict(status='running', passed=False, oracle_freeze_commit='ec887f4',
                  fixture_correction_commit='23c8596', generated_from_surface=True, runs=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc, lake = shutil.which(args.cc), shutil.which(args.lake)
        if not cc or not lake:
            raise RuntimeError('Pinned Lake and a C compiler are required')
        cc, lake = str(Path(cc).absolute()), str(Path(lake).absolute())
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}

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
                source, '--entry', entry, '--calls', strategy, '--output', generated])
            run(label + '-admission', [CORE / '.lake/build/bin/vive', 'check', generated])
            return generated

        def native(label, generated, arity, flags):
            source, adapter, binary = out / (label + '.c'), out / (label + '-caller.c'), out / label
            source.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC',
                              'export', generated, 'surface_export', 'vive_outcome']))
            adapter.write_text(caller(arity, 2))
            run(label + '-compile', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                                    source, adapter, '-o', binary])
            return binary

        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD']).strip(),
                      compiler=run('compiler', [cc, '--version']).splitlines()[0],
                      lake=run('lake', [lake, '--version']).strip())
        cases, source = oracle.corpus(), HERE / 'program.vive'
        report['cases'] = cases
        profiles = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized':
                    ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        report['profiles'] = profiles
        for strategy in ('inline', 'shared'):
            for entry in oracle.ENTRIES:
                label = strategy + '-' + entry
                selected = [c for c in cases if c['entry'] == entry]
                inputs = [','.join(map(str, c['inputs'])) or '-' for c in selected]
                wanted = [observed(c) for c in selected]
                generated = emit(label, source, entry, strategy)
                actual = [json.loads(line) for line in run(label + '-reference', [lake,
                    'env', 'lean', '--run', HERE.parent / 'results/Reference.lean',
                    generated, 'surface_export', *inputs]).splitlines()]
                assert actual == wanted, (label, 'reference', actual, wanted)
                for profile, flags in profiles.items():
                    binary = native(label + '-' + profile, generated, len(selected[0]['inputs']), flags)
                    actual = [json.loads(line) for line in run(label + '-' + profile + '-run', [binary, *inputs]).splitlines()]
                    assert actual == wanted, (label, profile, actual, wanted)
                report['runs'].append(dict(strategy=strategy, entry=entry, cases=len(selected),
                    reference='passed', native={profile: 'passed' for profile in profiles},
                    output_sentinels_on_trap='unchanged'))
                save()
        # A tag-corrupting backend mutation still admits in Core but violates the oracle.
        mutated = out / 'wrong-tag.vive'
        text = (out / 'inline-direct.vive').read_text()
        assert re.search(r'\bset v0 1\b', text)
        mutated.write_text(re.sub(r'\bset v0 1\b', 'set v0 0', text))
        run('mutation-check', [CORE / '.lake/build/bin/vive', 'check', mutated])
        binary = native('mutation', mutated, 3, ['-O2'])
        actual = json.loads(run('mutation-run', [binary, '0,0,0']))
        assert actual['ok'] and actual != observed({'inputs': [0, 0, 0], 'expected': oracle.expected('direct', [0, 0, 0])})
        report['mutation'] = dict(admitted=True, detected=True, observed=actual)
        edited = out / 'edited.vive'
        old = 'pub direct(ok:Bool, n:N, e:Code) -> Result[N,Code] {\n    return Ok(choose(ok, n, e)?);'
        new = old.replace('choose(ok, n, e)?', 'choose(ok, n, e)? + 1')
        assert source.read_text().count(old) == 1
        edited.write_text(source.read_text().replace(old, new))
        generated = emit('edit', edited, 'direct', 'inline')
        binary = native('edit', generated, 3, ['-O2'])
        actual = json.loads(run('edit-run', [binary, '1,3,0']))
        assert actual == {'inputs': [1, 3, 0], 'ok': True, 'words': [0, 4], 'fault': None}
        report['source_edit'] = dict(detected=True, observed=actual)
        sys.path.insert(0, str(HERE.parent))
        from integration import execute_core
        bins = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
        report['standalone'] = []
        for i, case in enumerate(oracle.scalar_corpus()):
            directory = out / f'scalar-{i}'; directory.mkdir()
            generated = directory / 'program.vive'
            inputs = case['inputs']
            # CLI bool literals use JSON booleans, unlike raw callable word inputs.
            if inputs[0] not in (0, 1) or inputs[1] > 31 or inputs[2] > 7:
                continue  # These are tested at the callable boundary above.
            run(f'scalar-{i}-surface', [sys.executable, ROOT / 'surface/vive', 'emit-core', source,
                '--entry', 'scalar', '--inputs', json.dumps([bool(inputs[0]), *inputs[1:]]), '--output', generated])
            actual, _, _ = execute_core(generated, directory, cc, bins)
            assert all(value == case['expected'] for value in actual.values()), (case, actual)
            report['standalone'].append({**case, 'observed': actual}); save()
        report.update(status='passed', passed=True, limitations=[
            'Bounded scalar Results only; no implicit error conversion, resource cleanup or cancellation.',
            'Standalone runs cover the 24 admitted argument lists; four invalid word inputs use callable admission guards.',
            'Modeled traps only; C renderer/compiler trusted and actual machine faults not injected.',
            'No token-efficiency, performance, deployment-size or general correctness claim.'])
        save(); print(f'PASS: {len(cases)} cases x2 strategies; reference/O0/O2/sanitized, mutation, edit and 24 standalone clients')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error, file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
