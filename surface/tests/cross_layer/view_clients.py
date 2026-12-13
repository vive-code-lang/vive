"""Replay frozen literal answers through a source file and a relocated bundle."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

from scripts.lean_tools import lake_for

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'


def run(argv, cwd=ROOT):
    return subprocess.check_output(list(map(str, argv)), cwd=cwd, text=True)


def routes(project, names, work, core=CORE, runner=run, *, driver=None):
    """Exercise the authored exports and the same names through a relocated bundle."""
    yield 'source', project, {name: name for name in names}
    out = work / 'exports'
    flags = [arg for name in names for arg in ('--entry', name)]
    driver = driver or [core.parent/'vive']
    runner([*driver, 'emit-core-exports', project, *flags, '--bundle', '--output-dir', out])
    manifest = json.loads((out/'manifest.json').read_text())
    entries = {e['entry']: e['core_entry'] for e in manifest['entries']}
    yield 'bundle', out / manifest['core_module'], entries


def libraries(source, names, directory, cc, core=CORE, runner=run, *, driver=None):
    """Build the status ABI to test both values and untouched refusal slots."""
    targets = [arg for name, worker in names.items() for arg in (worker, 'vive_' + name)]
    driver = driver or [core/'.lake/build/bin/nativeC']
    runner([*driver, 'export-many', source, directory, *targets])
    units = [directory / ('vive_' + name + '.c') for name in names]
    darwin = sys.platform == 'darwin'
    for optimization in ('O0', 'O3'):
        path = directory / (optimization + ('.dylib' if darwin else '.so'))
        runner([cc, '-std=c11', '-' + optimization, '-fPIC', '-dynamiclib' if darwin else '-shared',
                '-I', core/'runtime', *units, '-o', path])
        yield optimization, path


def main(check, projects):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lake')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = parser.parse_args()
    lake = lake_for(CORE, args.lake)
    work = args.output.resolve()
    work.mkdir(parents=True)
    report = dict(revision=run(['git', 'rev-parse', 'HEAD']).strip(), reference=[], native=[])
    try:
        for project, entries in projects:
            directory = work/project.stem
            directory.mkdir()
            check(project, entries, directory, lake=lake, cc=args.cc, report=report)
        report['status'] = 'passed'
        print(f"{len(report['reference'])} Reference and {len(report['native'])} native observations passed.")
    except Exception as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        (work/'report.json').write_text(json.dumps(report, indent=2) + '\n')
