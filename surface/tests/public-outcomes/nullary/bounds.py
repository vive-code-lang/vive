"""Independent unused 1/3/5-tag and singleton-payload boundaries."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT / 'surface/tests'))
from propagation.transport import caller


def main():
    parser = argparse.ArgumentParser()
    for name in ('lake', 'cc', 'core-tools-built-from'):
        parser.add_argument('--' + name, required=True)
    for name in ('artifacts', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    if cc is None:
        raise RuntimeError('Native compiler required')
    env = dict(os.environ, PATH=str(lake.parent) + os.pathsep + os.environ['PATH'])
    cases = json.loads((HERE / 'bounds.json').read_text())['cases']
    report = dict(status='running', freeze='449fa142', source=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        core_tools=args.core_tools_built_from, groups={}, controls=[], commands=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        args.report.write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env,
                                capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)),
                                       exit_code=result.returncode, stderr_bytes=len(result.stderr.encode())))
        if result.returncode:
            raise RuntimeError((label, result.returncode, result.stderr[-2000:]))
        return result

    def expected(row):
        return dict(inputs=row['inputs'], ok=row['expected']['status']=='returned',
                    words=row['expected']['words'], fault=None)

    def reference(label, source, rows):
        run(label + '-admit', [CORE / '.lake/build/bin/vive', 'check', source])
        result = run(label, [lake, 'env', 'lean', '--run', ROOT / 'surface/tests/results/Reference.lean',
                            source, 'surface_export', *[','.join(map(str, r['inputs'])) for r in rows]])
        return [json.loads(line) for line in result.stdout.splitlines()]

    def native(label, source, rows, flags, sanitized=False):
        c, host, binary = [out / (label + suffix) for suffix in ('.c', '-host.c', '.bin')]
        c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                                           source, 'surface_export', 'vive_outcome']).stdout)
        host.write_text(caller(5, 1))
        run(label + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime', c, host, '-o', binary])
        result = run(label, [binary, *[','.join(map(str, r['inputs'])) for r in rows]])
        if sanitized:
            assert not result.stderr
        return [json.loads(line) for line in result.stdout.splitlines()]

    save()
    try:
        assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT).strip()
        run('core-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        report['compiler'] = run('compiler-version', [cc, '--version']).stdout.splitlines()[0]
        for strategy in ('inline', 'shared'):
            source = out / (strategy + '.vive')
            run(strategy + '-emit', [ROOT / 'surface/vive', 'emit-core-export', HERE / 'bounds.vive',
                                    '--entry', 'ignored', '--calls', strategy, '--output', source])
            observed = reference(strategy + '-reference', source, cases)
            assert observed == list(map(expected, cases))
            group = report['groups'][strategy] = dict(reference=observed, native={})
            for profile, flags in [('O0', ['-O0']), ('O2', ['-O2']),
                                   ('sanitized', ['-O1', '-g', '-fno-pie', '-no-pie',
                                                  '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
                observed = native(strategy + '-' + profile, source, cases, flags, profile=='sanitized')
                assert observed == list(map(expected, cases))
                group['native'][profile] = observed
            text = source.read_text()
            formals = re.search(r'(?m)^proc surface_export in (.*?) ok ', text)[1].split()
            names = [word.split(':')[0] for word in formals]
            for kind, pattern, case_id in [
                ('missing-first-bound', rf'(?m)^  le {names[0]} 0 else \w+\n', 'invalid-tag-0-1'),
                ('missing-mixed-padding', rf'(?m)^  eq {names[4]} 0 else \w+\n', 'mixed-field-0-1')]:
                changed, count = re.subn(pattern, '', text, count=1); assert count == 1
                mutant = out / (strategy + '-' + kind + '.vive'); mutant.write_text(changed)
                row = next(c for c in cases if c['id'] == case_id)
                ref = reference(strategy + '-' + kind + '-ref', mutant, [row])[0]
                actual = native(strategy + '-' + kind, mutant, [row], ['-O2'])[0]
                wrong = dict(inputs=row['inputs'], ok=True, words=[7], fault=None)
                assert ref == actual == wrong and wrong != expected(row)
                report['controls'].append(dict(id=strategy + '-' + kind, case=case_id,
                                               admitted=True, detected=True, reference=ref, native=actual))
            save()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == report['source']
        assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT).strip()
        report.update(status='passed', reference_count=90, native_count=270)
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
