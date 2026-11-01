#!/usr/bin/env python3
"""Compare qualified explicit and normal-loop artifacts without relabeling pins."""
import argparse
import importlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
evidence = importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--explicit', type=Path, required=True)
    parser.add_argument('--normal', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    target = args.report.resolve(); assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
    roots = dict(explicit=args.explicit.resolve(), normal=args.normal.resolve())
    records = {name: json.loads((path / 'report.json').read_text()) for name, path in roots.items()}
    for record in records.values(): evidence.validate(record)
    assert records['explicit']['route'] == 'ordinary-explicit-reader-policy-controls-v1'
    assert records['explicit']['normal_gate'] == 'admitted'
    assert records['normal']['route'] == 'normal-retained-reader-loop-scope-v1'
    assert records['explicit']['runs'] == records['normal']['runs']
    assert len({r['core_tools_built_from'] for r in records.values()}) == 1
    pins = [records[k]['source_revision'] for k in ('explicit', 'normal')]
    # Receiver-only commits may differ. The compiler, runtime and independent
    # physical observer must be identical; preserve each actual source pin.
    guarded = ['core', 'surface/compiler', 'surface/tools',
        'surface/tests/resources/failure-scope/loops/manual-keep.vive',
        'surface/tests/resources/failure-scope/loops/manual-replace.vive',
        'surface/tests/resources/failure-scope/loops/observer.c']
    assert not subprocess.check_output(['git', 'diff', *pins, '--', *guarded], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', *guarded,
        str(Path(__file__).relative_to(ROOT))], cwd=ROOT, text=True).strip()
    data = dict(status='running', route='normal-loop-matched-artifacts-v1',
        source_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_dirty=False, qualification_sources=dict(zip(('explicit', 'normal'), pins)),
        core_tools_built_from=records['normal']['core_tools_built_from'], commands=[], native=[],
        source_review='Different receiver-only checkpoints; guarded compiler, runtime and physical observer sources are identical.',
        whole_agent_gate=False, scope='Eight matched O2 artifacts with identical independent runtime histories; no new execution or complete deployment claim.')

    def save():
        temporary = target.with_suffix('.tmp'); temporary.write_text(json.dumps(data, indent=2) + '\n'); temporary.replace(target)

    def run(label, argv):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, capture_output=True, text=True, timeout=30)
        def norm(s):
            for name, path in roots.items(): s = str(s).replace(str(path), '$' + name.upper() + '_RUNS')
            return str(s).replace(str(ROOT), '$VIVE_ROOT')
        data['commands'].append(dict(label=label, argv=[norm(a) for a in argv],
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        assert result.returncode == 0 and not result.stderr
        return result.stdout

    save()
    try:
        for policy in ('keep', 'replace'):
            for strategy in ('inline', 'shared'):
                for entry in ('run', 'early'):
                    label = '-'.join((policy, strategy, entry)); row = dict(policy=policy, strategy=strategy, entry=entry)
                    compilers = []
                    for name, root in roots.items():
                        commands = {c['label']: c for c in records[name]['commands']}
                        assert commands[label + '-O2-build']['argv'][:3] == ['clang-18', '-std=c11', '-O2']
                        compilers.append(commands['compiler-version']['stdout'])
                        directory = root / 'native' / label; binary = directory / 'O2'
                        sections = run(name + '-' + label + '-sections', ['size', '-A', '-d', binary])
                        sizes = {f[0]: int(f[1]) for line in sections.splitlines()
                            if len(f := line.split()) == 3 and f[0].startswith('.') and f[1].isdigit()}
                        symbols = run(name + '-' + label + '-symbols', ['nm', '-S', '--size-sort', binary])
                        exported = next(int(line.split()[1], 16) for line in symbols.splitlines()
                            if len(line.split()) == 4 and line.split()[3] == 'vive_loop')
                        dynamic = run(name + '-' + label + '-dependencies', ['readelf', '-d', binary])
                        row[name] = dict(elf_bytes=binary.stat().st_size,
                            c_bytes=(directory / 'generated.c').stat().st_size,
                            text_bytes=sizes['.text'], export_bytes=exported,
                            needed=re.findall(r'\(NEEDED\).*?\[([^]]+)\]', dynamic))
                    assert compilers[0] == compilers[1]
                    assert row['explicit']['needed'] == row['normal']['needed']
                    data['native'].append(row); save()
        assert len(data['native']) == 8
        data['size_gate'] = dict(no_text_regression=all(
            r['normal']['text_bytes'] <= r['explicit']['text_bytes'] for r in data['native']))
        assert data['size_gate']['no_text_regression']
        data['status'] = 'passed'; save()
        print('PASS: eight matched artifacts; no text regression against fresh explicit controls')
    except BaseException:
        data['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
