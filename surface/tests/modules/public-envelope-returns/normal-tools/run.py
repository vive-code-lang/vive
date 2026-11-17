"""Fixed #442 adapter of the delivered #438 ordinary editor transaction.

Source/API/Core only; saved candidate phases are replayed separately.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

PROFILE = Path(__file__).resolve().parent
HERE = PROFILE.parent
ROOT = HERE.parents[3]
POLICY_ENTRY = 'relay'
PACKET = '183d5be25c984fea024a7de6354e68643b1ed139'
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(path):
    info = path.stat()
    return dict(size=info.st_size, mtime_ns=info.st_mtime_ns, inode=info.st_ino,
                sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--tools-source', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    require(args.output.is_absolute() and args.output.resolve().is_relative_to(Path('/tmp')),
            '--output must be a fresh absolute /tmp directory')
    require(all(re.fullmatch(r'[0-9a-f]{40}', value) for value in (args.revision, args.tools_source)),
            '--revision and --tools-source require full commits')
    require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], stale=[], publications=[], phases=[],
                  runtime='not-run; independent effect receiver not attached')
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == args.revision and git('rev-parse', args.tools_source) == args.tools_source, 'HEAD/tool-source differs')
        guarded = ['core', 'surface/compiler', 'surface/tools', 'surface/vive',
                   str(HERE.relative_to(ROOT)),
                   'surface/tests/modules/public-owning-contracts/sources.py',
                   'surface/tests/modules/public-owning-consumers/sources.py',
                   str(PRIOR.relative_to(ROOT))]
        require(not git('status', '--porcelain', '--untracked-files=no', '--', *guarded),
                'guarded source dirty')
        tools = {name: ROOT/'core/.lake/build/bin'/name
                 for name in ('vive', 'declarations', 'surfaceCompiler')}
        paths = [*tools.values(), args.lake, args.lake.parent/'lean', ROOT/'surface/vive',
                 Path(__file__).resolve(), PROFILE/'PLAN.json', PROFILE/'PHASE-PUBLICATIONS.json',
                 PROFILE/'CONTRACT.md', HERE/'sources.py', HERE/'CASES.json', HERE/'ORIGINS.json',
                 ROOT/'surface/tests/modules/public-owning-consumers/sources.py',
                 ROOT/'surface/tests/modules/public-owning-contracts/sources.py',
                 PRIOR/'provider.vive']
        frozen = {str(path): identity(path) for path in paths}
        protocol = json.loads((PROFILE/'PLAN.json').read_text())
        publications = json.loads((PROFILE/'PHASE-PUBLICATIONS.json').read_text())
        packet = json.loads((HERE/'CASES.json').read_text())
        require(protocol['packet_revision'] == publications['packet_revision'] == PACKET, 'packet pin differs')
        for name in ('sources.py', 'CASES.json', 'ORIGINS.json'):
            relative = (HERE/name).relative_to(ROOT).as_posix()
            require((HERE/name).read_bytes() == subprocess.check_output(['git','show',PACKET+':'+relative], cwd=ROOT),
                    'frozen packet changed: '+name)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1',
                   PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH', ''))

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', *guarded),
                    'guarded tracked source changed')
            for path, before in frozen.items():
                info = Path(path).stat()
                require((info.st_size, info.st_mtime_ns, info.st_ino) ==
                        (before['size'], before['mtime_ns'], before['inode']),
                        'tool/input changed: '+path)

        def run(label, argv, expected=0):
            guard()
            command = list(map(str, argv))
            started = time.monotonic()
            try:
                result = subprocess.run(command, cwd=ROOT/'core', env=env,
                    capture_output=True, text=True, timeout=120)
                record = dict(label=label, argv=command, expected=expected,
                              exit=result.returncode, stdout=result.stdout,
                              stderr=result.stderr, seconds=time.monotonic()-started)
            except subprocess.TimeoutExpired as error:
                def text(value):
                    return value.decode(errors='replace') if isinstance(value, bytes) else value or ''
                record = dict(label=label, argv=command, expected=expected, exit=None,
                              stdout=text(error.stdout), stderr=text(error.stderr),
                              seconds=time.monotonic()-started, timeout=True)
                report['commands'].append(record)
                save()
                raise
            report['commands'].append(record)
            save()
            require(result.returncode == expected,
                    label+': unexpected exit '+str(result.returncode))
            guard()
            return result

        spec = importlib.util.spec_from_file_location('public_policy_editor_sources', HERE/'sources.py')
        sources = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sources)
        root_a = sources.materialize(out/'graph', repo=ROOT, treatment='candidate', client='a')
        root_b = root_a.with_name('client_b.vive')
        root_b.write_text(sources.client_source('candidate', 'b'))
        roots = {'a': root_a, 'b': root_b}
        policy = root_a.parent/'writer_policy.vive'
        provider = out/'provider.vive'
        provider.write_bytes((PRIOR/'provider.vive').read_bytes())
        files = [root_a, root_b, policy, policy.with_name('writer_contract.vive'), provider]
        original = {str(path): path.read_bytes() for path in files}
        provider_identity = identity(provider)
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        frontend = ROOT/'surface/vive'
        old_domain, new_domain = 'pub domain Guard = 0..1;', 'pub domain Guard = 0..0;'
        require(policy.read_text().count(old_domain) == 1, 'one exact policy Guard declaration required')
        plan = dict(revision=revision, tools_source_declared=args.tools_source, packet_revision=PACKET,
            protocol=protocol, phase_publications=publications, tools_and_inputs=frozen,
            scope='Candidate-only two-client graph: normal provider-bound one-client-body transaction after imported public policy domain change; Source/API/Core admission only.',
            dependency_change=[old_domain, new_domain], body_change=['p.Guard(gate)', 'p.Guard(0)'],
            expected=dict(stale_refusals=2, successful_body_publications=2,
                          stale_code='E_STALE', client_APIs='unchanged',
                          policy_API='only Guard bounds and fingerprint change',
                          final_bytes='all graph/provider bytes restored exactly'),
            phases=['before', 'narrowed-policy-before-client-body-edit', 'client-a-edited', 'restored'],
            runtime='Not run; saved graph snapshots are inputs for separately frozen actor expectations. No hook command or observer ABI is invented.',
            limits=['Only Source graph/provider files are covered by no-mutation assertions; reports/caches are separate.',
                    'Prebuilt stat/hash identities do not establish clean-build provenance or prevent noncooperating writers.',
                    'No native/Reference execution, ELF, Rust outputs, cost, native theorem or complete agent transaction claim.'])
        (out/'plan.json').write_text(json.dumps(plan, indent=2)+'\n')
        report.update(status='running', revision=revision, tools_source_declared=args.tools_source,
                      packet_revision=PACKET, scope=plan['scope'])
        save()

        def snapshot():
            return {str(path): identity(path) for path in files}

        def phase(name):
            directory = out/'phases'/name
            directory.mkdir(parents=True)
            for path in files:
                (directory/path.name).write_bytes(path.read_bytes())
            report['phases'].append(dict(name=name, directory=str(directory), files=snapshot(),
                                         runtime='not-run'))
            save()

        def api(label, path, entry):
            return json.loads(run(label, [frontend, 'api', path, '--entry', entry, *options]).stdout)

        def inspect(label, client, bounds):
            reply = json.loads(run(label, [frontend, 'edit', 'inspect', roots[client],
                                          '--entry', 'run', '--context', *options]).stdout)
            require(reply['validation'] == 'surface-check-passed' and
                    reply['context_status'] == 'checked-signatures', 'inspection lacks checked context')
            require(reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure',
                    'inspection revision is not provider-bound')
            details = reply['context']
            require(details['domains']['writer_policy.Guard'] == bounds, 'stale dependency bounds')
            require(details['functions']['writer_policy.finish']['parameters'] ==
                    [['report', 'writer_contract.WriteState', 'take'],
                     ['gate', 'writer_policy.Guard'], ['post', 'Bool']], 'policy signature differs')
            relay = details['functions']['writer_policy.relay']
            require(relay['parameters'] == [['report', 'writer_contract.WriteState', 'take'],
                    ['gate', 'writer_policy.Guard']] and relay['result'] == 'writer_contract.WriteState',
                    'public exact nominal relay signature differs')
            for owner, finalizer in [('Clean', 'drop_clean'), ('Dirty', 'drop_dirty'),
                                     ('Uncertain', 'drop_uncertain')]:
                require(details['resources']['writer_contract.'+owner]['trap_finalizer'] ==
                        'writer_contract.'+finalizer, 'finalizer origin differs: '+owner)
            require(identity(provider) == provider_identity, 'provider was modified')
            return reply

        def apis(label):
            return {**{client: api(label+'-'+client, path, 'run') for client, path in roots.items()},
                    'policy': api(label+'-policy', policy, POLICY_ENTRY)}

        def emit_phase(label):
            directory = out/'admission'/label
            directory.mkdir(parents=True)
            for client, source in roots.items():
                for mode in ('inline', 'shared'):
                    target = directory/(client+'-'+mode+'.vive')
                    run(label+'-'+client+'-'+mode+'-Surface', [frontend, 'emit-core-export', source,
                        '--entry', 'run', '--calls', mode, *options, '--output', target])
                    run(label+'-'+client+'-'+mode+'-Core', [tools['vive'], 'check', target])

        initial_api = apis('api-before')
        expected = packet['policy_api']['candidate']
        selected = initial_api['policy']
        for key in ('module', 'profile', 'functions', 'domains', 'sums'):
            require(selected[key] == expected[key], 'selected relay API differs: '+key)
        require(set(selected['resources']) == set(expected['resources']), 'relay resource closure differs')
        for key in expected['forbidden_api_keys']:
            require(key not in selected, 'forbidden physical API field: '+key)
        api_text = json.dumps(selected)
        require(all(name not in api_text for name in expected['forbidden_api_types']), 'private/unreachable relay type leaked')
        before = {c: inspect('inspect-before-'+c, c, [0, 1]) for c in roots}
        bodies = {}
        for client, reply in before.items():
            body = reply['body']
            require(original[str(roots[client])].decode().count(body) == 1 and
                    body.count('p.Guard(gate)') == 1, 'one exact selected conversion body required')
            bodies[client] = out/(client+'-replacement-body.vive')
            bodies[client].write_text(body.replace('p.Guard(gate)', 'p.Guard(0)', 1))
        phase('before')

        policy.write_text(policy.read_text().replace(old_domain, new_domain, 1))
        narrowed_api = apis('api-policy-narrowed')
        require(all(narrowed_api[c] == initial_api[c] for c in roots), 'dependency changed client API')
        expected_policy = dict(initial_api['policy'])
        expected_policy['domains'] = dict(expected_policy['domains'])
        expected_policy['domains']['writer_policy.Guard'] = [0, 0]
        require(narrowed_api['policy']['fingerprint'] != initial_api['policy']['fingerprint'],
                'dependency API fingerprint unchanged')
        require({k:v for k,v in narrowed_api['policy'].items() if k != 'fingerprint'} ==
                {k:v for k,v in expected_policy.items() if k != 'fingerprint'},
                'policy API changed beyond Guard bounds')
        for client in roots:
            unchanged = snapshot()
            result = run('stale-'+client, [frontend, 'edit', 'apply', roots[client],
                '--entry', 'run', '--expect', before[client]['revision'],
                '--body-file', bodies[client], *options], expected=2)
            error = json.loads(result.stderr)
            require(error['status'] == 'rejected' and error['code'] == 'E_STALE',
                    'unrelated stale edit refusal')
            require(snapshot() == unchanged, 'stale apply modified owned graph/provider files')
            report['stale'].append(dict(client=client, code='E_STALE', files_unchanged=True))
            save()
        fresh = {c: inspect('inspect-narrowed-'+c, c, [0, 0]) for c in roots}
        require(all(fresh[c]['revision'] != before[c]['revision'] for c in roots),
                'external dependency did not change client revision')
        require(all(fresh[c]['provider_revision'] == before[c]['provider_revision'] for c in roots),
                'unchanged provider identity differs')
        phase('narrowed-policy-before-client-body-edit')

        def apply(label, revision, body_file, expected_text):
            unchanged = snapshot()
            result = json.loads(run(label, [frontend, 'edit', 'apply', root_a, '--entry', 'run',
                '--expect', revision, '--body-file', body_file, *options]).stdout)
            require(result['status'] == 'applied' and result['core_admission'] == 'not-run',
                    'ordinary apply did not publish checked Source body')
            require(result['revision'] != revision, 'body publication did not change revision')
            require(root_a.read_text() == expected_text, 'apply changed bytes outside selected body')
            require(all(identity(path) == unchanged[str(path)] for path in files if path != root_a),
                    'successful apply changed another graph/provider file')
            report['publications'].append(dict(label=label, reply=result, only_client_a_modified=True))
            save()
            return result

        original_a = original[str(root_a)].decode()
        expected_a = original_a.replace(before['a']['body'], bodies['a'].read_text(), 1)
        applied = apply('apply-fresh-client-a', fresh['a']['revision'], bodies['a'], expected_a)
        edited_api = apis('api-client-a-edited')
        require(edited_api == narrowed_api, 'valid body edit changed APIs')
        edited = inspect('inspect-client-a-edited', 'a', [0, 0])
        require(edited['revision'] == applied['revision'] and edited['body'] == bodies['a'].read_text(),
                'fresh edited body/revision differs')
        phase('client-a-edited')
        emit_phase('client-a-edited')

        restore_body = out/'restore-client-a-body.vive'
        restore_body.write_text(before['a']['body'])
        apply('restore-client-a-body', edited['revision'], restore_body, original_a)
        policy.write_bytes(original[str(policy)])
        require(all(path.read_bytes() == original[str(path)] for path in files), 'restore byte mismatch')
        require(apis('api-restored') == initial_api, 'restored APIs differ')
        restored = {c: inspect('inspect-restored-'+c, c, [0, 1]) for c in roots}
        require(all(restored[c]['revision'] == before[c]['revision'] for c in roots),
                'byte-identical graph/provider did not restore revision')
        phase('restored')
        emit_phase('restored')
        report.update(status='passed', inspect_before=before, inspect_narrowed=fresh,
                      inspect_edited=edited, inspect_restored=restored,
                      counts=dict(stale=len(report['stale']), publications=len(report['publications']),
                                  phases=len(report['phases'])))
        require(report['counts'] == dict(stale=2, publications=2, phases=4), 'incomplete transaction')
        require(len(report['commands']) == 39 and
                sum(row['exit'] == 0 for row in report['commands']) == 37 and
                sum(row['exit'] == 2 for row in report['commands']) == 2 and
                all(row['exit'] == row['expected'] for row in report['commands']), 'incomplete39-command transaction')
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        report['actual_exit'] = code
        report['command_exits'] = {str(value): sum(row['exit'] == value for row in report['commands'])
                                  for value in {row['exit'] for row in report['commands']}}
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status', 'failure', 'counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
