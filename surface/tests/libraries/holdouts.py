#!/usr/bin/env python3
"""Later, literal boundary cases; not relabeled as preimplementation evidence."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(HERE.parent))
from propagation.transport import caller


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--lake', required=True)
    args = p.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = str(Path(shutil.which(args.lake)).absolute())
    cc = shutil.which('clang')
    if not cc:
        raise RuntimeError('system Clang is required')
    env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', '')}
    report = dict(status='running', passed=False, provenance='Postimplementation literal holdouts', runs=[])

    def save():
        args.report.write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, rejection=None):
        r = subprocess.run([str(x) for x in argv], cwd=CORE, env=env, capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(r.stdout); (out / (label + '.stderr')).write_text(r.stderr)
        if rejection:
            assert r.returncode and rejection in r.stderr.lower(), (label, r.returncode, r.stderr)
        else:
            assert r.returncode == 0, (label, r.returncode, r.stderr)
        return r.stdout

    save()
    try:
        report['git_base'] = run('git', ['git', 'rev-parse', 'HEAD']).strip()
        report['compiler'] = run('compiler', [cc, '--version']).splitlines()[0]
        for strategy in ('inline', 'shared'):
            for entry, inputs, expected in (
                ('shadow', ['3'], [(True, [0, 4], False)]),
                ('faulted', ['0', '1', '2'], [(True, [1, 0], False), (True, [0, 1], False), (False, [], True)]),
                ('boolean', ['0', '1', '2'], [(True, [1, 0], False), (True, [0, 1], False), (False, [], False)]),
                ('foreign', ['1'], None),
            ):
                label = strategy + '-' + entry
                generated = out / (label + '.vive')
                run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', HERE / 'holdouts.vive',
                    '--core-library', HERE / 'holdout-library.vive', '--lake', lake, '--entry', entry,
                    '--calls', strategy, '--output', generated])
                run(label + '-check', [CORE / '.lake/build/bin/vive', 'check', generated])
                reference = [lake, 'env', 'lean', '--run', HERE.parent / 'results/Reference.lean', generated, 'surface_export', *inputs]
                export = [CORE / '.lake/build/bin/nativeC', 'export', generated, 'surface_export', 'vive_outcome']
                if entry == 'foreign':
                    run(label + '-reference', reference, rejection='foreign')
                    run(label + '-export', export, rejection='foreign')
                    report['runs'].append(dict(strategy=strategy, entry=entry, reference='rejected foreign leaf', native='rejected without grant'))
                    save(); continue
                rows = [json.loads(line) for line in run(label + '-reference', reference).splitlines()]
                assert [(r['ok'], r['words'], r['fault'] is not None) for r in rows] == expected, rows
                c, adapter = out / (label + '.c'), out / (label + '-caller.c')
                c.write_text(run(label + '-export', export)); adapter.write_text(caller(1, 2))
                for profile, flags in (('O2', ['-O2']), ('sanitized', ['-O1', '-g', '-fsanitize=address,undefined'])):
                    binary = out / (label + '-' + profile)
                    run(label + '-' + profile + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime', c, adapter, '-o', binary])
                    native = [json.loads(line) for line in run(label + '-' + profile + '-run', [binary, *inputs]).splitlines()]
                    assert [(r['ok'], r['words']) for r in native] == [(ok, words) for ok, words, fault in expected], native
                symbols = run(label + '-symbols', ['nm', '-g', '--defined-only', binary])
                assert [line.split()[-1] for line in symbols.splitlines() if line.split()[-1].startswith('vive_')] == ['vive_outcome']
                report['runs'].append(dict(strategy=strategy, entry=entry, reference=rows,
                    native='O2 and ASan/UBSan passed; sentinels unchanged on failure', public_symbols=['vive_outcome']))
                save()
        report.update(status='passed', passed=True, limitations=[
            'Later holdouts; no preimplementation claim or arbitrary runtime fault injection.',
            'Native bool transport reports failure without the reference fault message.',
            'Foreign provider was refused, not executed; no grant or trusted provider semantics claimed.'])
        save(); print('PASS: 14 reference and 28 native holdouts; foreign refusal in both strategies')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error); return 1


if __name__ == '__main__':
    raise SystemExit(main())
