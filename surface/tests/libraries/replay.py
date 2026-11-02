#!/usr/bin/env python3
"""Replay checked-library source through the public Surface/Core/native path."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import oracle

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(HERE.parent))
from propagation.transport import caller


def observation(case):
    e = case['expected']
    return {'inputs': case['inputs'], 'ok': e['status'] == 'returned',
            'words': e.get('words', []), 'fault': None}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--lake', required=True)
    p.add_argument('--cc', default='clang')
    p.add_argument('--suite', choices=('words', 'singletons'), default='words')
    args = p.parse_args()
    report = dict(status='running', passed=False, oracle_freeze_commit='0ec84e6' if args.suite == 'words' else 'ffe921a',
                  suite=args.suite,
                  generated_from_surface=True, runs=[], rejections=[], controls=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        tmp = args.report.with_suffix('.json.tmp')
        tmp.write_text(json.dumps(report, indent=2) + '\n'); tmp.replace(args.report)

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc, lake = shutil.which(args.cc), shutil.which(args.lake)
        if not cc or not lake:
            raise RuntimeError('Pinned Lake and a C compiler are required')
        cc, lake = str(Path(cc).absolute()), str(Path(lake).absolute())
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}

        def run(label, argv, code=0):
            r = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                               capture_output=True, text=True, timeout=180)
            (out / (label + '.stdout')).write_text(r.stdout)
            (out / (label + '.stderr')).write_text(r.stderr)
            if r.returncode != code:
                raise RuntimeError(f'{label}: expected exit {code}, got {r.returncode}: {r.stderr[-2000:]}')
            return r

        fixtures = HERE if args.suite == 'words' else HERE / 'singletons'
        library, source = fixtures / 'library.vive', fixtures / 'program.vive'

        def emit(label, entry, strategy, src=source, lib=library):
            generated = out / (label + '.vive')
            run(label + '-surface', [ROOT / 'surface/vive', 'emit-core-export', src,
                '--core-library', lib, '--lake', lake, '--entry', entry, '--calls', strategy,
                '--output', generated])
            run(label + '-admission', [CORE / '.lake/build/bin/vive', 'check', generated])
            return generated

        def native(label, generated, arity, flags):
            c, adapter, binary = out / (label + '.c'), out / (label + '-caller.c'), out / label
            c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                generated, 'surface_export', 'vive_outcome']).stdout)
            adapter.write_text(caller(arity, 2))
            run(label + '-compile', [cc, '-std=c11', *flags, '-I', CORE / 'runtime', c, adapter, '-o', binary])
            return binary

        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD']).stdout.strip(),
                      compiler=run('compiler', [cc, '--version']).stdout.splitlines()[0],
                      lake=run('lake', [lake, '--version']).stdout.strip())
        literal = json.loads((fixtures / 'cases.json').read_text()) if args.suite == 'singletons' else None
        cases = literal['cases'] if literal else oracle.corpus(); report['cases'] = cases
        entries = sorted({c['entry'] for c in cases})
        profiles = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized':
                    ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        report['profiles'] = profiles
        for strategy in ('inline', 'shared'):
            for entry in entries:
                label = strategy + '-' + entry
                selected = [c for c in cases if c['entry'] == entry]
                inputs = [','.join(map(str, c['inputs'])) for c in selected]
                wanted = [observation(c) for c in selected]
                generated = emit(label, entry, strategy)
                result = run(label + '-reference', [lake, 'env', 'lean', '--run',
                    HERE.parent / 'results/Reference.lean', generated, 'surface_export', *inputs])
                actual = [json.loads(line) for line in result.stdout.splitlines()]
                assert actual == wanted, (label, 'reference', actual, wanted)
                for profile, flags in profiles.items():
                    binary = native(label + '-' + profile, generated, len(selected[0]['inputs']), flags)
                    actual = [json.loads(line) for line in run(label + '-' + profile + '-run', [binary, *inputs]).stdout.splitlines()]
                    assert actual == wanted, (label, profile, actual, wanted)
                report['runs'].append(dict(strategy=strategy, entry=entry, cases=len(selected),
                    reference='passed', native={profile: 'passed' for profile in profiles},
                    output_sentinels_on_trap='unchanged')); save()
        rejected = json.loads((HERE / 'rejected.json').read_text()) if literal is None else {
            'prefix': 'module reject; domain N=0..7; domain Done=5..5; domain Zero=0..0; domain Code=2..3;',
            'cases': [{**case, 'code': 'S_LIBRARY'} for case in literal['rejected']]}
        for case in rejected['cases']:
            src = out / (case['name'] + '-source.vive')
            src.write_text(rejected['prefix'] + case['source'])
            argv = [ROOT / 'surface/vive', 'check', src]
            if case['name'] != 'missing-library':
                argv += ['--core-library', library, '--lake', lake]
            r = run(case['name'], argv, code=2)
            diagnostic = json.loads(r.stderr)['diagnostic']
            assert diagnostic['code'] == case['code'], (case, diagnostic)
            report['rejections'].append(dict(name=case['name'], diagnostic=diagnostic)); save()
        if literal is not None:
            # A physically present word must still be checked, even if its
            # Surface domain is a singleton. Never replace it with the constant.
            for entry, result, prototype, inputs, wanted in (
                ('present', 'Done,Zero', 'only_ok', ['0', '4', '5'],
                 [(True, [1, 0]), (False, []), (True, [0, 5])]),
                ('error', 'Done,Zero', 'final', ['0', '1'],
                 [(False, []), (True, [0, 5])]),
            ):
                src = out / (entry + '-source.vive')
                src.write_text(rejected['prefix'] + f'{prototype}(n:N)->Result[{result}];'
                    f'pub {entry}(n:N)->Result[{result}]{{return {prototype}(n);}}')
                for strategy in ('inline', 'shared'):
                    label = strategy + '-' + entry
                    generated = emit(label, entry, strategy, src=src)
                    rows = [json.loads(line) for line in run(label + '-reference', [lake, 'env', 'lean', '--run',
                        HERE.parent / 'results/Reference.lean', generated, 'surface_export', *inputs]).stdout.splitlines()]
                    assert [(r['ok'], r['words']) for r in rows] == wanted
                    binary = native(label, generated, 1, ['-O2'])
                    actual = [json.loads(line) for line in run(label + '-run', [binary, *inputs]).stdout.splitlines()]
                    assert [(r['ok'], r['words']) for r in actual] == wanted
                    report['controls'].append(dict(name=label, later_holdout=True, observed=actual))
            generated = out / 'wrong-singleton.vive'
            text = (out / 'inline-none.vive').read_text()
            assert 'set v1 5' in text
            generated.write_text(text.replace('set v1 5', 'set v1 0'))
            run('mutant-check', [CORE / '.lake/build/bin/vive', 'check', generated])
            binary = native('mutant', generated, 1, ['-O2'])
            actual = json.loads(run('mutant-run', [binary, '1']).stdout)
            assert actual['ok'] and actual['words'] == [0, 0]
            report['controls'].append(dict(name='wrong-singleton-mutation', admitted=True, detected=True, observed=actual))
            report.update(status='passed', passed=True, limitations=[
                'Singleton payload reconstruction only; present words remain guarded.',
                'No new source type, resource cleanup, ABI elision or size claim.',
                'Later present-word holdouts are separate from the frozen twelve-case corpus.'])
            save(); print('PASS: 12 singleton cases x2 strategies; four rejections, ten later reference/native holdouts and mutation')
            return 0
        # A fresh invocation must use changed declarations, not cached binding facts.
        changed = out / 'changed-library.vive'
        text = library.read_text(); start, rest = text.split('\nproc shared', 1)
        changed.write_text(re.sub(r'\bn\b', 'other', start) + '\nproc shared' + rest)
        r = run('changed-contract', [ROOT / 'surface/vive', 'check', source,
            '--core-library', changed, '--lake', lake], code=2)
        assert json.loads(r.stderr)['diagnostic']['code'] == 'S_LIBRARY'
        report['controls'].append(dict(name='changed-input-contract', rejected=True))
        # Meaning-changing provider edit with unchanged API must reach output.
        changed.write_text(text.replace('set value 2', 'set value 3'))
        generated = emit('provider-edit', 'direct', 'inline', lib=changed)
        binary = native('provider-edit', generated, 1, ['-O2'])
        actual = json.loads(run('provider-edit-run', [binary, '4']).stdout)
        assert actual == {'inputs': [4], 'ok': True, 'words': [0, 3], 'fault': None}
        report['controls'].append(dict(name='provider-body-edit', detected=True, observed=actual))
        # Preserve explicit formal-name correspondence, not accidental positional binding.
        mutated = out / 'reversed-arguments.vive'
        text = (out / 'inline-ordered.vive').read_text()
        match = re.search(r'call difference (\w+) (\w+) (\w+) (\w+)', text)
        assert match
        a, b, c, d = match.groups()
        mutated.write_text(text.replace(match[0], f'call difference {a} {c} {b} {d}'))
        run('mutant-admission', [CORE / '.lake/build/bin/vive', 'check', mutated])
        binary = native('mutant', mutated, 2, ['-O2'])
        actual = json.loads(run('mutant-run', [binary, '7,2']).stdout)
        assert actual['ok'] and actual != observation({'inputs': [7, 2], 'expected': oracle.expected('ordered', [7, 2])})
        report['controls'].append(dict(name='reversed-input-mutation', admitted=True, detected=True, observed=actual))
        report.update(status='passed', passed=True, limitations=[
            'Experimental callable word bridge only; no resource payloads, automatic cleanup or standalone entry for imported operations.',
            'Fresh checked query and final Core admission are separate; generated imports are not immutable dependency snapshots.',
            'No foreign host authority granted; native compiler/renderer trusted.',
            'This finite scalar corpus does not inject Core Fault or establish token/size/performance superiority.'])
        save(); print('PASS: 176 cases x2 strategies; reference/O0/O2/sanitized, nine rejections and three controls')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error, file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
