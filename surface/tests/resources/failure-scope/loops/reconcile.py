#!/usr/bin/env python3
"""Re-admit retained loop programs after a reviewed Core-only integration."""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
evidence = importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('baseline', 'malformed', 'mutation'):
        p.add_argument('--' + name + '-artifacts', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    p.add_argument('--artifacts', type=Path, required=True)
    args = p.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, pin, '--', 'core'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    roots = {name: getattr(args, name + '_artifacts').resolve() for name in ('baseline', 'malformed', 'mutation')}
    data = dict(status='running', source_revision=pin, core_tools_built_from=built,
        source_dirty=False, route='loop-core-reconciliation-v1', prior=[], commands=[], stdout_pool=[],
        admissions=0, exact_c=0, declaration_snapshots=0,
        scope='Fresh Core admission, unchanged declaration snapshots and byte-identical retained C after reviewed disposal proof/factoring. No runtime reexecution; original native/Reference results keep their own source pins.')
    def norm(value):
        value = str(value)
        for name, root in roots.items():
            value = value.replace(str(root), '$' + name.upper() + '_RUNS')
        return value.replace(str(out), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        tmp = out / 'report.tmp'
        tmp.write_text(json.dumps(data, indent=2) + '\n')
        tmp.replace(out / 'report.json')
    def run(label, argv, query=False):
        actual = subprocess.run(argv, cwd=ROOT, capture_output=True, timeout=180)
        row = dict(label=label, argv=[norm(x) for x in argv], exit_code=actual.returncode, stderr=norm(actual.stderr.decode()))
        if query:
            text = norm(actual.stdout.decode())
            if text not in data['stdout_pool']:
                data['stdout_pool'].append(text)
            row['stdout_receipt'] = data['stdout_pool'].index(text)
        else:
            row['stdout_bytes'] = len(actual.stdout)
        data['commands'].append(row)
        save()
        assert actual.returncode == 0 and not actual.stderr, (label, actual.stdout, actual.stderr)
        return actual.stdout
    save()
    try:
        for name, root in roots.items():
            old = json.loads((root / 'report.json').read_text())
            evidence.validate(old)
            assert old['route'] == 'internal-retained-reader-loop-scope-v1'
            assert not subprocess.check_output(['git', 'diff', old['source_revision'], pin, '--',
                'surface/compiler', 'surface/tools'], cwd=ROOT, text=True).strip()
            data['prior'].append(dict(kind=name, source=old['source_revision'], core_tools=old['core_tools_built_from']))
            for command in old['commands']:
                original = command['argv']
                argv = [x.replace('$RUNS', str(root)).replace('$VIVE_ROOT', str(ROOT)) for x in original]
                label = name + '-' + command['label']
                if original[:2] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check']:
                    run(label, argv)
                    data['admissions'] += 1
                elif original[0] == '$VIVE_ROOT/core/.lake/build/bin/declarations':
                    actual = run(label, argv, query=True)
                    previous_view = actual.decode().replace(str(root), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
                    assert json.loads(previous_view) == json.loads(command['stdout']), label
                    data['declaration_snapshots'] += 1
                elif original[0] == '$VIVE_ROOT/core/.lake/build/bin/nativeC':
                    actual = run(label, argv)
                    retained = Path(argv[2]).parent / 'generated.c'
                    assert actual == retained.read_bytes(), (label, retained)
                    data['exact_c'] += 1
        assert data['admissions'] == data['declaration_snapshots'] == 116 and data['exact_c'] == 16
        data['status'] = 'passed'
        save()
        print('PASS: 116 Core admissions / 116 exact declaration snapshots / 16 exact retained C exports')
    except BaseException:
        data['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
