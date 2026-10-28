#!/usr/bin/env python3
"""Compare default exports with the preimplementation compiler and real imports."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from replay import ROOT, SOURCES

BASE = '02b0ca1384aa16e1f0cc700458a791cc1abae4d0'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', baseline_revision=BASE, commands=[], defaults=[], apis=[], refusals=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2)+'\n')

    def run(label, argv, code=0):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True, capture_output=True, timeout=180)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode,
                                       stdout=result.stdout, stderr=result.stderr))
        save()
        assert result.returncode == code, (label, result.returncode, result.stderr)
        return result

    def state():
        assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
        return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()

    save()
    try:
        report['source_start'] = state()
        # Extract tracked compiler files only; no branches, worktree mutation or old binary reuse.
        paths = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', BASE, '--',
                                          'surface/compiler', 'surface/vive'], cwd=ROOT, text=True).splitlines()
        for name in paths:
            path = out/'baseline'/name; path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(subprocess.check_output(['git', 'show', BASE+':'+name], cwd=ROOT))
        before, after = out/'baseline/surface/vive', ROOT/'surface/vive'
        run('unchanged-fixtures', ['git', 'diff', '--exit-code', BASE, '--',
                                  *[source for source, _ in SOURCES.values()]])
        for key, (source, entry) in SOURCES.items():
            apis = [run(key+'-api-'+phase, [sys.executable, cli, 'api', source]).stdout
                    for phase, cli in [('before', before), ('after', after)]]
            assert apis[0] == apis[1]
            report['apis'].append(dict(source=str(source), api=json.loads(apis[0]), equal=True))
            for mode in ('inline', 'shared'):
                files = []
                for phase, cli in [('before', before), ('after', after)]:
                    label = key+'-'+mode+'-'+phase
                    path, mapping = out/(label+'.vive'), out/(label+'.map.json')
                    run(label, [sys.executable, cli, 'emit-core-export', source, '--entry', entry,
                                '--calls', mode, '--output', path, '--map', mapping])
                    files.append((path.read_bytes(), mapping.read_bytes()))
                assert files[0] == files[1], (key, mode)
                report['defaults'].append(dict(source=str(source), mode=mode, equal=True,
                                               source_bytes=len(files[0][0]), map_bytes=len(files[0][1])))
        # Exercise the actual checked public provider query, not a fabricated declaration table.
        output, mapping = out/'preserved.vive', out/'preserved.map.json'
        for mode in ('inline', 'shared'):
            output.write_text('previous source'); mapping.write_text('previous map')
            result = run('provider-collision-'+mode, [after, 'emit-core-export', SOURCES['left'][0],
                '--entry', 'left', '--calls', mode, '--export-name', 'probe',
                '--core-library', ROOT/'surface/tests/libraries/library.vive', '--core-query', 'compiled',
                '--lake', Path(args.lake).absolute(), '--output', output, '--map', mapping], code=3)
            assert not result.stdout
            assert 'collides with a public Core provider' in json.loads(result.stderr)['message']
            assert output.read_text() == 'previous source' and mapping.read_text() == 'previous map'
            report['refusals'].append(dict(mode=mode, outputs_unchanged=True, diagnostic=json.loads(result.stderr)))
        report['source_end'] = state()
        assert report['source_start'] == report['source_end']
        report['status'] = 'passed'
    except Exception as error:
        report.update(status='failed', error=str(error)); raise
    finally: save()


if __name__ == '__main__': main()
