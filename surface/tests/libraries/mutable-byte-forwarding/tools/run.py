"""Frozen normal static mutable-forwarding tool histories; temporary copies only."""
import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(ok, why):
    if not ok:
        raise ValueError(why)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')) and out != Path('/tmp'),
            'dedicated /tmp output required')
    lake = args.lake.resolve(strict=True)
    out.mkdir(exist_ok=False)
    work = out / 'work'
    work.mkdir()
    here = ROOT / 'surface/tests/libraries/mutable-byte-forwarding'
    plan = json.loads((here / 'tools/CASES.json').read_text())
    packet = json.loads((here / 'CASES.json').read_text())
    # Preserve the actual provider's relative import instead of flattening it.
    paths = ['mutable-byte-forwarding/source.vive',
             'mutable-byte-forwarding/byte_reborrow.vive',
             'mutable-byte-forwarding/provider.vive', 'mutable-bytes/provider.vive']
    for name in paths:
        destination = work / name
        destination.parent.mkdir(exist_ok=True)
        shutil.copy2(here.parent / name, destination)
    for original, name in [(Path(__file__), 'producer.py'),
                           (here / 'tools/CASES.json', 'CASES.json'),
                           (here / 'CASES.json', 'parent-CASES.json')]:
        shutil.copy2(original, out / name)
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(status='running', head=head, commands=[], events=[], snapshots={},
                  reference_observations=0, native_program_builds=0,
                  native_program_observations=0, limits=plan['limits'])
    source, library = [work / name for name in paths[:2]]
    options = ['--core-library', str(work / paths[2]), '--core-query', 'compiled',
               '--lake', str(lake)]

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def files():
        return {name: (work / name).read_bytes() for name in paths}

    def snapshot(label, context):
        report['snapshots'][label] = dict(
            context=context, files={name: data.decode('utf-8') for name, data in files().items()})

    def call(label, command, code=0):
        argv = [sys.executable, *map(str, command), *options]
        result = run_process(argv, cwd=ROOT, timeout=180)
        report['commands'].append(dict(label=label, argv=argv, returncode=result.returncode,
                                       stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == code, label + ': ' + result.stderr)
        return json.loads(result.stdout if code == 0 else result.stderr)

    def api(entry, label):
        result = call(label, [ROOT / 'surface/vive', 'api', source, '--entry', entry])
        require(result == packet['api_literals'][entry], 'exact canonical API ' + entry)

    def context(label, expected_functions):
        result = call(label, ['-m', 'surface.tools.context', source, '--entry', plan['entry'],
                              '--dependencies', '--format', 'structured'])
        require(result['profile'] == 'scalar-0-mutable-bytes' and
                result['validation'] == 'surface-check-passed' and
                result['revision_scope'] == 'complete-module-source-graph', 'normal context scope')
        functions = result['functions']
        require(set(functions) == set(expected_functions), 'exact dependency closure')
        require({fn['source'] for fn in functions.values()} == set(plan['context']['sources']),
                'exact source closure')
        root = functions[plan['entry']]
        require(root['body'] == 'static forwarding declaration', 'authored declaration kind')
        for key in ['declaration', 'bound_literals', 'parameters']:
            require(root[key] == plan['context'][key], 'static ' + key)
        for name, parameters in plan['context']['dependency_parameters'].items():
            if name in functions:
                require(functions[name]['parameters'] == parameters, 'dependency contract ' + name)
        return result

    def event(index, start):
        expected = plan['events'][index]
        require(len(report['commands']) - start == expected['cli_calls'],
                expected['id'] + ' command count')
        report['events'].append(expected['id'])
        save()

    try:
        initial = files()
        require(list(packet['api_literals']) == plan['api_entries'], 'seven frozen API entries')
        require(len(plan['api_entries']) == 7 and len(plan['events']) == 4 and
                plan['cli_calls'] == 13, 'frozen policy dimensions')
        start = len(report['commands'])
        checked = call('check', [ROOT / 'surface/vive', 'check', source, '--entry', plan['entry']])
        require(checked['status'] == 'checked' and checked['core_admission'] == 'not-run',
                'check scope')
        for entry in plan['api_entries']:
            api(entry, entry + '-api')
        original = context('original-context', plan['context']['functions'])
        require(files() == initial, 'read-only tool mutation')
        snapshot('original', original)
        event(0, start)

        for index, action in [(1, 'inspect'), (2, 'apply')]:
            start = len(report['commands'])
            command = [ROOT / 'surface/vive', 'edit', action, source, '--entry', plan['entry']]
            if action == 'apply':
                body = out / 'body.txt'
                body.write_text(plan['attempted_static_body'])
                command.extend(['--expect', original['revision'], '--body-file', body])
            result = call(plan['events'][index]['id'], command, plan['events'][index]['exit'])
            require(result['code'] == plan['events'][index]['code'] and files() == initial,
                    action + ' static refusal without mutation')
            event(index, start)

        start = len(report['commands'])
        before, after = plan['dependency_replace_once']
        text = library.read_text()
        require(text.count(before) == 1, 'unique physical imported body replacement')
        library.write_text(text.replace(before, after, 1))
        changed = files()
        require(changed[paths[1]] == initial[paths[1]].replace(before.encode(), after.encode(), 1) and
                all(changed[name] == initial[name] for name in [paths[0], *paths[2:]]),
                'exact imported edit; unchanged root and providers')
        fresh = context('changed-context', plan['changed_context_functions'])
        require(fresh['revision'] != original['revision'] and
                fresh['functions']['byte_reborrow.whole']['body'] == '{ return Err(0); }',
                'fresh dependency revision and exact body')
        api(plan['entry'], 'changed-seeded-api')
        require(files() == changed, 'fresh read-only tool mutation')
        snapshot('changed', fresh)
        event(3, start)
        require(len(report['commands']) == plan['cli_calls'], 'exact thirteen CLI calls')
        require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT,
                                        text=True).strip() == head, 'HEAD guard')
        report['status'] = 'passed'
        save()
        print(json.dumps(dict(status='passed', events=4, cli_commands=len(report['commands']))))
    except Exception as error:
        report.update(status='failed', error=str(error))
        save()
        raise


if __name__ == '__main__':
    main()
