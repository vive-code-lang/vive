"""Four public mutable-module tool histories; no program runtime qualification."""
import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process

p = argparse.ArgumentParser()
p.add_argument('--lake', type=Path, required=True)
p.add_argument('--output', type=Path, required=True)
a = p.parse_args()
out = a.output.resolve()
if not out.is_relative_to(Path('/tmp')) or out == Path('/tmp'):
    raise ValueError('dedicated /tmp output required')
out.mkdir()
work = out / 'work'
work.mkdir()
here = ROOT / 'surface/tests/libraries/mutable-byte-modules'
plan = json.loads((here / 'tools/CASES.json').read_text())
packet = json.loads((here / 'CASES.json').read_text())
paths = ['mutable-byte-modules/source.vive', 'mutable-byte-modules/byte_reborrow.vive',
         'mutable-byte-modules/provider.vive', 'mutable-bytes/provider.vive']
for original, name in [(here / 'source.vive', paths[0]), (here / 'byte_reborrow.vive', paths[1]),
                       (here / 'provider.vive', paths[2]),
                       (here.parent / 'mutable-bytes/provider.vive', paths[3])]:
    destination = work / name
    destination.parent.mkdir(exist_ok=True)
    shutil.copy2(original, destination)
for original, name in [(Path(__file__), 'producer.py'),
                       (here / 'tools/CASES.json', 'CASES.json'),
                       (here / 'CASES.json', 'parent-CASES.json')]:
    shutil.copy2(original, out / name)
head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
report = dict(status='running', head=head, commands=[], events=[], snapshots={},
              native_program_observations=0, limits=plan['limits'])
source = work / paths[0]
library = work / paths[1]
opts = ['--core-library', str(work / paths[2]), '--core-query', 'compiled',
        '--lake', str(a.lake.resolve(strict=True))]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def save():
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def files():
    return {name: (work / name).read_text() for name in paths}


def call(label, args, code=0):
    argv = [sys.executable, *map(str, args), *opts]
    result = run_process(argv, cwd=ROOT, timeout=180)
    report['commands'].append(dict(label=label, argv=argv, returncode=result.returncode,
                                   stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == code, label + ': ' + result.stderr)
    return json.loads(result.stdout if code == 0 else result.stderr)


def cli(label, action, *more, path=None, code=0):
    return call(label, [ROOT / 'surface/vive', *action, source if path is None else path,
                        '--entry', 'whole', *more], code)


def context(label):
    result = call(label, ['-m', 'surface.tools.context', source, '--entry', 'whole',
                          '--dependencies', '--format', 'structured'])
    require(result['profile'] == 'scalar-0-mutable-bytes' and
            result['validation'] == 'surface-check-passed', 'normal mutable context')
    require(result['functions']['whole']['parameters'] ==
            [['input', 'Bytes', 'edit'], ['a', 'byte_reborrow.Value'], ['b', 'byte_reborrow.Value']],
            'exact client canonical contract')
    return result


try:
    initial = files()
    require(cli('check', ['check'])['status'] == 'checked', 'normal check')
    require(len(packet['api_literals']) == 6, 'six APIs')
    for entry, expected in packet['api_literals'].items():
        actual = call(entry + '-api', [ROOT / 'surface/vive', 'api', source, '--entry', entry])
        require(actual == expected, 'exact canonical API ' + entry)
    report['events'].append('T01-check-and-six-APIs')
    original = context('original-context')
    dependencies = original['functions']
    for name, mode in [('byte_reborrow.whole', 'edit'), ('byte_reborrow.read_value', 'view'),
                       ('byte_reborrow.observe', 'view'), ('byte_reborrow.store_byte', 'edit')]:
        require(dependencies[name]['parameters'][0] == ['input', 'Bytes', mode], 'dependency access ' + name)
    root_inspected = cli('root-inspect', ['edit', 'inspect'])
    require(files() == initial, 'read-only tools mutation')
    report['snapshots']['original'] = dict(context=original, root_inspect=root_inspected, files=files())
    report['events'].append('T02-qualified-dependency-context')
    imported_inspected = cli('library-inspect', ['edit', 'inspect'], path=library)
    body = out / 'body.txt'
    body.write_text(plan['events'][2]['body'])
    applied = cli('library-apply', ['edit', 'apply'], '--expect', imported_inspected['revision'],
                  '--body-file', body, path=library)
    require(applied['status'] == 'applied', 'imported apply status')
    changed = files()
    require(changed[paths[1]] != initial[paths[1]] and
            all(changed[name] == initial[name] for name in [paths[0], *paths[2:]]),
            'exact physical imported edit')
    require(cli('edited-root-api', ['api']) == packet['api_literals']['whole'], 'body-stable root API')
    fresh = context('edited-root-context')
    require(fresh['revision'] != original['revision'] and
            'return Err(0);' in fresh['functions']['byte_reborrow.whole']['body'], 'fresh dependency revision/body')
    report['snapshots']['edited'] = dict(context=fresh, imported_inspect=imported_inspected, files=files())
    report['events'].append('T03-valid-imported-body-edit')
    before = files()
    stale = cli('stale-root-apply', ['edit', 'apply'], '--expect', root_inspected['revision'],
                '--body-file', body, code=2)
    require(stale['code'] == 'E_STALE' and files() == before, 'stale root refusal without mutation')
    report['events'].append('T04-stale-root-edit-refusal')
    require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == head,
            'HEAD guard')
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', events=4, cli_commands=len(report['commands']))))
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
