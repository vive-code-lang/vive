"""Four normal reborrow tool histories; no program runtime qualification."""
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
here = ROOT / 'surface/tests/libraries/byte-reborrows'
plan = json.loads((here / 'tools/CASES.json').read_text())
packet = json.loads((here / 'CASES.json').read_text())
# Preserve the real relative provider import; do not flatten the dependency.
paths = ['byte-reborrows/source.vive', 'byte-reborrows/provider.vive',
         'mutable-bytes/provider.vive']
for source, name in [(here / 'candidate.vive', paths[0]),
                     (here / 'provider.vive', paths[1]),
                     (here.parent / 'mutable-bytes/provider.vive', paths[2])]:
    destination = work / name
    destination.parent.mkdir(exist_ok=True)
    shutil.copy2(source, destination)
for source, name in [(Path(__file__), 'producer.py'),
                     (here / 'tools/CASES.json', 'CASES.json'),
                     (here / 'CASES.json', 'parent-CASES.json')]:
    shutil.copy2(source, out / name)
head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
report = dict(status='running', head=head, commands=[], events=[], snapshots={},
              native_program_observations=0,
              limits=plan['limits'])
source = work / paths[0]
opts = ['--core-library', str(work / paths[1]), '--core-query', 'compiled',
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
    r = run_process(argv, cwd=ROOT, timeout=180)
    report['commands'].append(dict(label=label, argv=argv, returncode=r.returncode,
                                   stdout=r.stdout, stderr=r.stderr))
    save()
    require(r.returncode == code, label + ': ' + r.stderr)
    return json.loads(r.stdout if code == 0 else r.stderr)

def cli(label, action, *more, code=0):
    return call(label, [ROOT / 'surface/vive', *action, source, '--entry', 'whole', *more], code)

def context(label):
    result = call(label, ['-m', 'surface.tools.context', source, '--entry', 'whole',
                          '--dependencies', '--format', 'structured'])
    require(result['profile'] == 'scalar-0-mutable-bytes' and
            result['validation'] == 'surface-check-passed', 'context profile')
    require(result['functions']['whole']['parameters'] ==
            [['input', 'Bytes', 'edit'], ['a', 'Value'], ['b', 'Value']],
            'exact caller edit contract')
    return result

try:
    initial = files()
    checked = cli('check', ['check'])
    require(checked['status'] == 'checked', 'normal check')
    require(len(packet['api_literals']) == 6, 'six frozen APIs')
    for entry, expected in packet['api_literals'].items():
        actual = call(entry + '-api', [ROOT / 'surface/vive', 'api', source, '--entry', entry])
        require(actual == expected, 'exact API ' + entry)
    report['events'].append('T01-check-and-six-APIs')
    original = context('original-context')
    dependencies = original['functions']
    for name, mode in [('read_value', 'view'), ('observe', 'view'), ('store_byte', 'edit')]:
        require(dependencies[name]['parameters'][0] == ['input', 'Bytes', mode],
                'dependency access ' + name)
    require(files() == initial, 'read-only tool mutation')
    report['snapshots']['original'] = dict(context=original, files=files())
    report['events'].append('T02-edit-view-context')
    inspected = cli('inspect', ['edit', 'inspect'])
    body = out / 'body.txt'
    body.write_text(plan['events'][2]['body'])
    applied = cli('apply', ['edit', 'apply'], '--expect', inspected['revision'], '--body-file', body)
    require(applied['status'] == 'applied', 'apply status')
    edited = files()
    require(edited[paths[0]] != initial[paths[0]] and
            all(edited[name] == initial[name] for name in paths[1:]), 'physical source/provider edit')
    require(cli('edited-api', ['api']) == packet['api_literals']['whole'], 'body-stable API')
    fresh = context('edited-context')
    require(fresh['revision'] != original['revision'] and
            'return Err(0);' in fresh['functions']['whole']['body'], 'fresh edited context')
    report['snapshots']['edited'] = dict(context=fresh, files=files())
    report['events'].append('T03-valid-body-edit')
    before = files()
    stale = cli('stale', ['edit', 'apply'], '--expect', inspected['revision'], '--body-file', body, code=2)
    require(stale['code'] == 'E_STALE' and files() == before, 'stale refusal without mutation')
    report['events'].append('T04-stale-edit-refusal')
    require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == head,
            'HEAD guard')
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', events=4, cli_commands=len(report['commands']))))
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
