#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Replay the frozen Surface deque range-drain histories on Core and native C."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[3]
CORE = ROOT / 'core'


def require_equal(actual, expected, stage):
    if actual != expected:
        raise RuntimeError(f'{stage}: expected {expected!r}, observed {actual!r}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = Path(shutil.which(args.cc) or args.cc).absolute()
    output = args.output.resolve()
    output.mkdir()
    env = {**os.environ, 'PATH': os.environ['PATH'] + os.pathsep + str(lake.parent)}
    report = dict(status='running', commands=[], reference=0, native=0)

    def save():
        (output / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(directory, label, command, stdin=None):
        argv = [str(arg) for arg in command]
        result = subprocess.run(argv, cwd=CORE, env=env, input=stdin, text=True,
                                capture_output=True, timeout=120)
        (directory / (label + '.stdout')).write_text(result.stdout)
        (directory / (label + '.stderr')).write_text(result.stderr)
        step = f'{directory.relative_to(output)}/{label}'
        report['commands'].append(dict(label=step, argv=argv, exit=result.returncode))
        save()
        if result.returncode != 0:
            raise RuntimeError(f'{step} exited {result.returncode}: {result.stderr.strip()}')
        return result.stdout

    try:
        report['source_revision'] = run(output, 'git-revision', ['git', 'rev-parse', 'HEAD']).strip()
        report['lake'] = run(output, 'lake-version', [lake, '--version']).strip()
        report['cc'] = run(output, 'cc-version', [cc, '--version']).splitlines()[0]
        for filename, cases_name in (('application.vive', 'CASES.json'),
                                     ('early-release.vive', 'EARLY-RELEASE.json')):
            fixture = output / Path(filename).stem
            fixture.mkdir()
            packet = json.loads((PACKET / cases_name).read_text())
            cases = packet['cases']
            arguments = [','.join(map(str, row['inputs'])) + '/' + str(row['deny_allocation']) for row in cases]
            tape = ''.join(' '.join(map(str, [*row['inputs'], row['deny_allocation']])) + '\n' for row in cases)
            reference_expected = [row['reference_expected'] for row in cases]
            # The four-slot word backing allocates 4 * (8 bytes + 1 occupancy flag).
            # All successful acquisitions release that exact block once. Refused
            # acquisition never owns a block. No case requests growth.
            native_expected = [dict(returned=True, words=row['words'], attempts=1,
                                    requested_bytes=36, releases=int(row['deny_allocation'] == -1),
                                    null_frees=0, live_blocks=0) for row in cases]
            source = fixture / filename
            (fixture / 'std').mkdir()
            shutil.copyfile(PACKET / source.name, source)
            shutil.copyfile(ROOT / 'surface/std/deque.vive', fixture / 'std/deque.vive')
            options = ['--core-library', ROOT / 'core/std/deque_into_iter.vive', '--core-query', 'compiled', '--lake', lake]
            run(fixture, 'surface-check', [ROOT / 'surface/vive', 'check', source, *options])
            tools = CORE / '.lake/build/bin'
            for mode in ('inline', 'shared'):
                stage = f'{fixture.name}/{mode}'
                directory = fixture / mode
                directory.mkdir()
                lowered = directory / 'lowered.vive'
                source_map = directory / 'source-map.json'
                run(directory, 'surface-export', [ROOT / 'surface/vive', 'emit-core-export', source,
                    '--entry', packet['entry'], '--calls', mode, '--output', lowered, '--map', source_map, *options])
                if not json.loads(source_map.read_text())['mappings']:
                    raise RuntimeError(f'{stage}: empty Surface source map')
                run(directory, 'core-check', [tools / 'vive', 'check', lowered])
                reference = run(directory, 'reference', [lake, 'env', 'lean', '--run',
                    ROOT / packet['reference'], lowered, *arguments])
                require_equal([json.loads(line) for line in reference.splitlines()], reference_expected, f'{stage} Reference')
                report['reference'] += len(cases)
                unit = run(directory, 'native-export', [tools / 'nativeC', 'export', lowered, 'surface_export', 'vive_deque_drain'])
                (directory / 'unit.c').write_text(unit)
                observer = directory / 'observer.c'
                shutil.copyfile(PACKET / observer.name, observer)
                for optimization in ('O0', 'O2'):
                    binary = directory / optimization
                    run(directory, f'{optimization}-build', [cc, '-std=c11', f'-{optimization}',
                        '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration',
                        '-I', CORE / 'runtime', observer, '-o', binary])
                    observed = run(directory, optimization, [binary], tape)
                    require_equal([json.loads(line) for line in observed.splitlines()], native_expected, f'{stage} {optimization}')
                    report['native'] += len(cases)
        report['status'] = 'passed'
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        save()
        print(json.dumps({k: report[k] for k in ('status', 'reference', 'native')}))


if __name__ == '__main__':
    main()
