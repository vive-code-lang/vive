"""Four frozen normal two-module Words-window tool histories; temporary copies only."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[6]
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
    here = ROOT / 'surface/tests/libraries/word-spans/modules'
    plan = json.loads((here / 'tools/CASES.json').read_text())
    apis = json.loads((here / 'APIS.json').read_text())['entries']
    paths = ['source.vive', 'word_library.vive', 'provider.vive']
    for name in paths:
        shutil.copy2(here / name, work / name)
    for original, name in [(Path(__file__), 'producer.py'),
                           (here / 'tools/CASES.json', 'CASES.json'),
                           (here / 'APIS.json', 'APIS.json')]:
        shutil.copy2(original, out / name)
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(status='running', head=head, commands=[], events=[], snapshots={},
                  reference_observations=0, native_program_builds=0,
                  native_program_observations=0, limits=plan['limits'])
    source = work / 'source.vive'
    options = ['--core-library', str(work / 'provider.vive'), '--core-query', 'compiled',
               '--lake', str(lake)]

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def files():
        return {name: (work / name).read_bytes() for name in paths}

    def snapshot(label, **metadata):
        report['snapshots'][label] = dict(
            files={name: data.decode('utf-8') for name, data in files().items()}, **metadata)

    def call(label, command, code=0):
        argv = [sys.executable, *map(str, command), *options]
        result = run_process(argv, cwd=ROOT, timeout=180)
        report['commands'].append(dict(label=label, argv=argv, returncode=result.returncode,
                                       stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == code, label + ': ' + result.stderr)
        return json.loads(result.stdout if code == 0 else result.stderr)

    def cli(label, action, *extra, code=0):
        return call(label, [ROOT / 'surface/vive', *action, source,
                            '--entry', plan['entry'], *extra], code)

    def api(entry, label):
        result = call(label, [ROOT / 'surface/vive', 'api', source, '--entry', entry])
        require(result == apis[entry], 'exact independently frozen API ' + entry)

    def check_context(result, expected_functions, expected_body, expected_calls):
        require(result['module'] == 'word_client' and result['entry'] == plan['entry'],
                'exact context module and entry')
        for key in ['domains', 'sums']:
            require(result[key] == plan['context'][key], 'exact context ' + key)
        functions = result['functions']
        require(set(functions) == set(expected_functions), 'exact selected dependency closure')
        root = functions[plan['entry']]
        for key in ['parameters', 'result']:
            require(root[key] == plan['context'][key], 'exact root context ' + key)
        require(root['body'] == expected_body and root['calls'] == expected_calls,
                'exact root body and calls')
        if 'word_library.read_at' in functions:
            require(functions['word_library.read_at']['parameters'] == plan['context']['provider_parameters'] and
                    functions['word_library.read_at']['result'] == 'word_library.Read' and
                    functions['word_library.read_at']['body'] == 'Core binding', 'exact readonly provider context')

    def context(label, expected_functions, expected_body, expected_calls):
        result = call(label, ['-m', 'surface.tools.context', source, '--entry', plan['entry'],
                              '--dependencies', '--format', 'structured'])
        require(result['profile'] == plan['context']['profile'] and
                result['validation'] == 'surface-check-passed', 'normal readonly-Words context')
        check_context(result, expected_functions, expected_body, expected_calls)
        return result

    def event(index, start):
        expected = plan['events'][index]
        require(len(report['commands']) - start == expected['cli_calls'],
                expected['id'] + ' command count')
        report['events'].append(expected['id'])
        save()

    try:
        initial = files()
        require(list(apis) == plan['api_entries'] and len(apis) == 8, 'eight frozen APIs')
        require(len(plan['events']) == 4 and plan['cli_calls'] == 15, 'frozen policy dimensions')
        start = len(report['commands'])
        checked = cli('check', ['check'])
        require(checked['status'] == 'checked' and checked['profile'] == plan['context']['profile'] and
                checked['core_admission'] == 'not-run', 'normal check scope')
        for entry in plan['api_entries']:
            api(entry, entry + '-api')
        require(files() == initial, 'check/API mutation')
        event(0, start)

        start = len(report['commands'])
        original = context('original-context', plan['context']['functions'],
                           plan['context']['body'], plan['context']['calls'])
        inspected = cli('original-inspect', ['edit', 'inspect'], '--context')
        require(inspected['profile'] == plan['context']['profile'] and
                inspected['validation'] == 'surface-check-passed' and
                inspected['body'] == plan['context']['body'] and
                inspected['context_status'] == 'checked-signatures' and
                inspected['revision_scope'] == 'surface-source-graph-and-core-provider-closure',
                'provider-bound original inspect')
        check_context(inspected['context'], plan['inspected_context_functions'],
                      plan['context']['body'], plan['context']['calls'])
        require(files() == initial, 'context/inspect mutation')
        snapshot('original', context=original, inspect=inspected)
        event(1, start)

        start = len(report['commands'])
        body = out / 'body.txt'
        body.write_text(plan['replacement_body'])
        applied = cli('root-apply', ['edit', 'apply'], '--expect', inspected['revision'],
                      '--body-file', body)
        require(applied['status'] == 'applied' and applied['validation'] == 'surface-check-passed' and
                applied['profile'] == plan['context']['profile'] and
                applied['revision'] != inspected['revision'] and
                applied['provider_revision'] == inspected['provider_revision'], 'fresh checked root edit')
        changed = files()
        before, after = plan['context']['body'].encode(), plan['replacement_body'].encode()
        require(initial['source.vive'].count(before) == 1, 'unique original root body')
        require(changed['source.vive'] == initial['source.vive'].replace(before, after, 1) and
                changed['provider.vive'] == initial['provider.vive'] and
                changed['word_library.vive'] == initial['word_library.vive'], 'exact physical one-body edit')
        api(plan['entry'], 'edited-read-window-api')
        fresh = context('edited-context', plan['edited_context_functions'],
                        plan['replacement_body'], [])
        require(fresh['revision'] != original['revision'] and files() == changed,
                'fresh source revision; read-only refreshed tools')
        snapshot('edited', context=fresh, apply=applied)
        event(2, start)

        start = len(report['commands'])
        stale = cli('stale-apply', ['edit', 'apply'], '--expect', inspected['revision'],
                    '--body-file', body, code=plan['events'][3]['exit'])
        require(stale['code'] == plan['events'][3]['code'] and files() == changed,
                'stale old inspected revision refusal without mutation')
        event(3, start)
        require(len(report['commands']) == plan['cli_calls'], 'exact fifteen CLI calls')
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
