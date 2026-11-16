"""Five frozen Words-forwarding CLI/editor histories; mutate temporary copies only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[6]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths
from surface.tests.cross_layer.processes import run_process


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')) and out != Path('/tmp'), 'dedicated /tmp output required')
    out.mkdir(exist_ok=False)
    work = out / 'work'
    here = ROOT / 'surface/tests/libraries/word-spans/forwarding'
    plan = json.loads((here / 'tools/CASES.json').read_text())
    apis = json.loads((here / 'APIS.json').read_text())
    paths = ['source.vive', 'word_forward_library.vive', 'provider.vive',
             'explicit/source.vive', 'explicit/word_forward_library.vive',
             'source-only/source.vive', 'source-only/word_forward_flags.vive',
             'nominal/alias/source.vive', 'nominal/alias/word_forward_units.vive']
    for name in paths:
        destination = work / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(here / name, destination)
    for original, name in [(Path(__file__), 'producer.py'), (here / 'tools/CASES.json', 'CASES.json'),
                           (here / 'APIS.json', 'APIS.json')]:
        shutil.copy2(original, out / name)
    code_paths = [*compiler_paths(ROOT),
                  *sorted((ROOT / 'surface/tools').glob('*.py')), ROOT / 'surface/vive']
    code_digests = {}
    for path in code_paths:
        relative = path.relative_to(ROOT)
        destination = out / 'code-snapshot' / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, destination)
        code_digests[str(relative)] = digest(path)
    lake = args.lake.resolve(strict=True)
    host = ROOT / 'core/.lake/build/bin/declarations'
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report = dict(status='running', base_revision=head, producer_sha256=digest(out / 'producer.py'),
                  plan_sha256=digest(out / 'CASES.json'), commands=[], events=[], snapshots={},
                  code_digests=code_digests, reference_observations=0, native_program_builds=0,
                  native_program_observations=0, limits=plan['limits'],
                  declaration_host=dict(target='declarations', lake=str(lake), lake_sha256=digest(lake),
                                        binary_before=digest(host) if host.exists() else None))
    # Normal CLI queries swallow successful build streams. This transparent shim
    # records the real Lake command/result, then reproduces its streams and exit.
    shim = out / 'lake'
    shim.write_text('#!' + sys.executable + '\n' +
        'import json,os,subprocess,sys,time\nfrom pathlib import Path\n' +
        'real=Path(' + repr(str(lake)) + ')\n' +
        'env=dict(os.environ);env["PATH"]=str(real.parent)+os.pathsep+env.get("PATH","")\n' +
        'command=[str(real),*sys.argv[1:]]\n' +
        'result=subprocess.run(command,env=env,capture_output=True,text=True)\n' +
        'record=dict(argv=command,cwd=os.getcwd(),returncode=result.returncode,stdout=result.stdout,stderr=result.stderr)\n' +
        'Path(' + repr(str(out)) + ').joinpath("host-build-"+str(time.time_ns())+".json").write_text(json.dumps(record))\n' +
        'sys.stdout.write(result.stdout);sys.stderr.write(result.stderr);sys.exit(result.returncode)\n')
    shim.chmod(0o755)
    options = ['--core-library', str(work / 'provider.vive'), '--core-query', 'compiled', '--lake', str(shim)]
    sources = {'main': work / 'source.vive', 'explicit': work / 'explicit/source.vive',
               'source_only': work / 'source-only/source.vive', 'nominal': work / 'nominal/alias/source.vive'}

    def files():
        return {name: (work / name).read_bytes() for name in paths}

    def save():
        report['declaration_host']['requests'] = [json.loads(path.read_text()) for path in sorted(out.glob('host-build-*.json'))]
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def snapshot(label, **metadata):
        report['snapshots'][label] = dict(files={name: data.decode() for name, data in files().items()}, **metadata)
        save()

    def call(label, cohort, command, code=0):
        argv = [sys.executable, *map(str, command), *(options if cohort in ('main', 'explicit') else [])]
        result = run_process(argv, cwd=ROOT, timeout=180)
        report['commands'].append(dict(label=label, argv=argv, returncode=result.returncode,
                                       stdout=result.stdout, stderr=result.stderr))
        save()
        require(result.returncode == code, label + ': ' + result.stderr)
        return json.loads(result.stdout if code == 0 else result.stderr)

    def api(cohort, entry, label):
        result = call(label, cohort, [ROOT / 'surface/vive', 'api', sources[cohort], '--entry', entry])
        expected = apis['entries'][entry] if cohort in ('main', 'explicit') else apis['control_entries'][cohort]
        require(result == expected, 'exact frozen selected API ' + cohort + '/' + entry)
        return result

    def context(cohort, entry, label):
        result = call(label, cohort, ['-m', 'surface.tools.context', sources[cohort], '--entry', entry,
                                      '--dependencies', '--format', 'structured'])
        require(result['validation'] == 'surface-check-passed' and
                result['revision_scope'] == 'complete-module-source-graph', 'normal dependency context scope')
        return result

    def alias_context(cohort, entry, expected, label):
        value = context(cohort, entry, label)
        require(value['profile'] == expected.get('profile', 'scalar-0-readonly-words'), 'context profile')
        functions = value['functions']
        require(set(functions) == set(expected['functions']), 'exact selected dependency closure ' + label)
        root = functions[entry]
        require(root['body'] == 'static forwarding declaration', 'authored static kind')
        for key in ('declaration', 'bound_literals', 'parameters', 'result'):
            require(root[key] == expected[key], 'exact static context ' + label + '/' + key)
        require(root['calls'] == [expected['functions'][1]], 'exact alias call target')
        for name, parameters in plan['dependency_parameters'].items():
            if name in functions:
                require(functions[name]['parameters'] == parameters, 'exact dependency parameters ' + name)
        return value

    def event(index, start):
        item = plan['events'][index]
        require(len(report['commands']) - start == item['cli_calls'], 'event command count ' + item['id'])
        report['events'].append(item['id'])
        save()

    try:
        require(head.startswith(plan['producer_base']), 'expected published producer base')
        initial = files()
        snapshot('initial')
        start = len(report['commands'])
        checked = call('main-check', 'main', [ROOT / 'surface/vive', 'check', sources['main'], '--entry', plan['entry']])
        require(checked['status'] == 'checked' and checked['core_admission'] == 'not-run', 'Source-only check scope')
        for entry in plan['main_entries']:
            api('main', entry, entry + '-api')
        for cohort in ('source_only', 'nominal'):
            api(cohort, 'run', cohort + '-api')
        require(files() == initial, 'check/API mutation')
        event(0, start)

        start = len(report['commands'])
        contexts = {entry: alias_context('main', entry, expected, entry + '-context')
                    for entry, expected in plan['contexts'].items()}
        for cohort, expected in plan['control_contexts'].items():
            contexts[cohort] = alias_context(cohort, 'run', expected, cohort + '-context')
        require(files() == initial, 'context mutation')
        snapshot('alias-contexts', contexts=contexts)
        event(1, start)

        start = len(report['commands'])
        body = out / 'body.txt'
        body.write_text(plan['static']['attempted_body'])
        for action in ('inspect', 'apply'):
            command = [ROOT / 'surface/vive', 'edit', action, sources['main'], '--entry', plan['entry']]
            if action == 'apply':
                command.extend(['--expect', contexts[plan['entry']]['revision'], '--body-file', body])
            refusal = call('static-' + action, 'main', command, plan['static'][action + '_exit'])
            require(refusal['code'] == plan['static']['code'] and files() == initial, 'static E_ENTRY with no mutation')
        event(2, start)

        start = len(report['commands'])
        api('explicit', plan['entry'], 'explicit-original-api')
        inspected = call('explicit-inspect', 'explicit', [ROOT / 'surface/vive', 'edit', 'inspect', sources['explicit'],
                                                         '--entry', plan['entry'], '--context'])
        require(inspected['validation'] == 'surface-check-passed' and
                inspected['body'] == plan['explicit']['original_body'] and
                inspected['revision_scope'] == plan['explicit']['revision_scope'] and
                inspected['context_status'] == 'checked-signatures', 'fresh provider-bound explicit inspect')
        require(set(inspected['context']['functions']) == set(plan['explicit']['inspected_context_functions']),
                'inspect root plus direct signatures only')
        require(files() == initial, 'explicit API/inspect mutation')
        snapshot('explicit-inspected', inspect=inspected)
        body.write_text(plan['explicit']['replacement_body'])
        applied = call('explicit-apply', 'explicit', [ROOT / 'surface/vive', 'edit', 'apply', sources['explicit'],
                      '--entry', plan['entry'], '--expect', inspected['revision'], '--body-file', body])
        require(applied['status'] == 'applied' and applied['validation'] == 'surface-check-passed' and
                applied['revision'] != inspected['revision'] and
                applied['provider_revision'] == inspected['provider_revision'], 'checked edit; unchanged provider revision')
        changed = files()
        before, after = [plan['explicit'][key].encode() for key in ('original_body', 'replacement_body')]
        require(initial['explicit/source.vive'].count(before) == 1 and
                changed['explicit/source.vive'] == initial['explicit/source.vive'].replace(before, after, 1),
                'exact one-body physical edit')
        require(all(changed[name] == data for name, data in initial.items() if name != 'explicit/source.vive'),
                'all libraries/provider/alias/control files unchanged')
        api('explicit', plan['entry'], 'explicit-edited-api')
        fresh = context('explicit', plan['entry'], 'explicit-edited-context')
        require(set(fresh['functions']) == set(plan['explicit']['edited_context_functions']) and
                fresh['functions'][plan['entry']]['body'] == plan['explicit']['replacement_body'] and
                fresh['functions'][plan['entry']]['calls'] == [] and files() == changed,
                'fresh edited body and contracted dependency closure')
        snapshot('explicit-edited', apply=applied, context=fresh)
        event(3, start)

        start = len(report['commands'])
        stale = call('explicit-stale-apply', 'explicit', [ROOT / 'surface/vive', 'edit', 'apply', sources['explicit'],
                     '--entry', plan['entry'], '--expect', inspected['revision'], '--body-file', body], plan['events'][4]['exit'])
        require(stale['code'] == plan['events'][4]['code'] and files() == changed, 'stale refusal; no mutation')
        event(4, start)
        require(len(report['commands']) == plan['cli_calls'], 'frozen total CLI count')
        require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == head, 'HEAD guard')
        require(all(digest(ROOT / name) == value for name, value in code_digests.items()), 'producer source guard')
        report['declaration_host']['binary_after'] = digest(host)
        save()
        requests = report['declaration_host']['requests']
        require(all(row['argv'][1:] == ['build', 'declarations'] and row['returncode'] == 0 for row in requests),
                'only successful declaration-host build requests')
        report['status'] = 'passed'
        save()
        print(json.dumps(dict(status='passed', events=len(report['events']), cli_commands=len(report['commands']),
                              declaration_host_build_requests=len(requests))))
    except Exception as error:
        report.update(status='failed', error=str(error))
        save()
        raise


if __name__ == '__main__':
    main()
