#!/usr/bin/env python3
"""Keep the non-equivalences explicit while checking actual Core observers."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def expected_lines():
    cases = json.loads((HERE / 'cases.json').read_text())['cases']
    assert len(cases) == 8
    result = []
    for source in ('with-drops.vive', 'without-drops.vive'):
        result.append('$CASES/' + source)
        for c in cases:
            if c['source'] != source: continue
            result.append(f"{c['entry']} flag={c['flag']} ok={str(c['ok']).lower()} outputs={c['outputs']} "
                          f"alloc=0 held=0 release=#[] byteRegions=0 opaque={c['opaque']} "
                          f"opaqueRelease=#[] fuel=(some {c['fuel']})")
    return result


def validate(data):
    assert data['status'] == 'passed' and data['oracle_freeze'] == '06cafc43'
    assert data['observations'] == 8 and len(data['commands']) == 3
    for row in data['commands']: assert row['exit_code'] == 0 and not row['stderr']
    assert data['commands'][-1]['stdout'].splitlines() == expected_lines()
    assert data['commands'][-1]['argv'][1:4] == ['env', 'lean', '--run']
    assert data['commands'][-1]['argv'][4:] == ['$CASES/Observe.lean', '$CASES/with-drops.vive', '$CASES/without-drops.vive']
    for source, row in zip(('with-drops.vive', 'without-drops.vive'), data['commands'][:2]):
        assert row['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', '$CASES/' + source]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--report', required=True, type=Path)
    args = parser.parse_args(); lake = args.lake.absolute()
    assert not args.report.exists()
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, 'HEAD', '--', 'core'], cwd=ROOT, text=True)
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    data = dict(status='running', source_revision=pin, core_tools_built_from=built,
                oracle_freeze='06cafc43', observations=8, commands=[])
    def norm(text):
        return text.replace(str(HERE), '$CASES').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(data, indent=2) + '\n')
    try:
        commands = [[ROOT / 'core/.lake/build/bin/vive', 'check', HERE / source]
                    for source in ('with-drops.vive', 'without-drops.vive')]
        commands.append([lake, 'env', 'lean', '--run', HERE / 'Observe.lean',
                         HERE / 'with-drops.vive', HERE / 'without-drops.vive'])
        for argv in commands:
            p = subprocess.run(list(map(str, argv)), cwd=ROOT / 'core', text=True, capture_output=True, timeout=120)
            data['commands'].append(dict(argv=[norm(str(a)) for a in argv], exit_code=p.returncode,
                                         stdout=norm(p.stdout), stderr=norm(p.stderr))); save()
            assert p.returncode == 0 and not p.stderr, (argv, p.stdout, p.stderr)
        data['status'] = 'passed'; validate(data); save()
        print('PASS:8 public/opaque/fuel observations; raw-frame and fuel differences retained')
    except BaseException:
        data['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
