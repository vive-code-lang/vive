"""Qualify installed-refresh AP01/AP02/AP03 with five fresh workers.

Prepare freezes raw test sources/profiles, not fault bundles. Run requires an
independent Root-reviewed approval before encoding AP01/AP03 bundles. AP02 only
exercises the unchanged production external comparison and launches no worker.
"""
import argparse
import base64
from copy import deepcopy
import os
from pathlib import Path
import re
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE = 'surface/tests/context/installed-refresh/'
BRIDGE = 'surface/tests/context/captured-bridge/'
CONTRACT = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
IO_HELPER = '7326903ae22efde737730e3f5a68f86f0c504d96'
OLD_HELPERS = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
OLD_COMPILER = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
WORKER = 'surface.tools.worker'
POLICY = 'surface.tools.profile_data'
BASE_WORKER = '1dc13e068d04025d73474296b9f4ab03b3068e45'
NEW_POLICY = '652994a34ccfc0418ad14597cd3e68e6591f5fc0'
BOUNDARY = "            current = _decode(query, request['provider'], anchor, limits)\n"
OLD_MEMBERS = [
    ('modules', '7424d57c541b777737726a9f50a50e368fbcb0c9', 29486),
    ('count_iteration', 'faaa0ac95756fbeb269f55ab177187ed68d65f09', 8141),
    ('failure_scopes', '4187a2870726fe9ae09a2134da38f550872d0eda', 14643),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('prepare', 'run'))
    parser.add_argument('--source-revision', required=True)
    for name in ('artifact', 'build-record', 'output'):
        parser.add_argument('--'+name, required=True, type=Path)
    parser.add_argument('--test-approval', type=Path, help='Root-reviewed regular JSON outside output; mandatory for run')
    args = parser.parse_args()

    # Only exact reviewed stdlib-only receiver helpers execute here.
    # No checkout compiler or captured member is imported by preparation.
    helper_rows = []
    def git(*words):
        result = subprocess.run(['git', *words], cwd=ROOT, capture_output=True, timeout=60, check=True)
        if result.stderr: raise RuntimeError('Git source read diagnostics')
        return result.stdout
    def load(name, pin, path):
        if name in sys.modules: raise RuntimeError('helper already loaded')
        raw = git('show', pin+':'+path)
        module = types.ModuleType(name); module.__file__ = str(ROOT/path); sys.modules[name] = module
        exec(compile(raw, 'git:'+pin+':'+path, 'exec', dont_inherit=True, optimize=sys.flags.optimize), module.__dict__)
        helper_rows.append((pin, path, raw))
        return module
    helper = load('_installed_approval_io', IO_HELPER, HERE+'io.py')
    require, blob, same = helper.require, helper.blob, helper.same
    decode, write, regular = helper.decode, helper.write, helper.regular
    out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT/HERE/'faults.py', 'promote and commit reviewed receiver first')
    require(sys.flags.optimize in (0, 1), 'only independently requested normal/-O modes')
    require(re.fullmatch('[0-9a-f]{40}', args.source_revision) is not None, 'full producing revision required')
    same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD differs from producing revision')
    require(not git('status', '--porcelain', '--untracked-files=normal'), 'dirty producing checkout')
    require(out.resolve() == out and out.is_relative_to(ROOT/'.local') and out != ROOT/'.local', 'canonical ignored task output required')
    if args.phase == 'prepare':
        require(not out.exists() and args.test_approval is None, 'prepare needs new output and no approval')
        out.mkdir(mode=0o700)
    else:
        require(out.is_dir() and args.test_approval is not None and not (out/'report.json').exists(), 'run once with prepared output and external approval')
    watched = {}; current = 'setup'
    report = dict(status='preparing' if args.phase == 'prepare' else 'running',
        source_revision=args.source_revision, producer_revision=PRODUCER, approval_revision=APPROVAL,
        contract_revision=CONTRACT, io_helpers_revision=IO_HELPER, python_optimize=sys.flags.optimize,
        argv=sys.argv, helpers=[], actors=[], comparisons=[], first_failure=None,
        plan=['A11-baseline', 'AP01-modules', 'AP01-count_iteration', 'AP01-failure_scopes', 'AP03-late-module-loader'],
        scope='AP01/AP02/AP03 only; five workers plus one external comparison. No pyc/framing or new positive cohort.',
        limits='Trusted bootstrap/Python/stdlib/filesystem and explicit test transformations; historical Core build assertion, no fresh build, public basis, client Core admission or native runtime claim.')
    report_path = out/('prepare.json' if args.phase == 'prepare' else 'report.json')
    def save(): write(report_path, report)
    def retain(path, raw):
        if path.exists(): same(path.read_bytes(), raw, 'prepared evidence differs')
        else: path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
        watched[path] = (raw, regular(path)); return path
    def guard():
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        require(not git('status', '--porcelain', '--untracked-files=normal'), 'dirty producing checkout')
        for path, (raw, identity) in watched.items():
            same(regular(path), identity, 'bound input identity changed'); same(path.read_bytes(), raw, 'bound input bytes changed')
    def addressed(pin, path, expected=None, size=None):
        raw = git('show', pin+':'+path)
        if expected is not None: same(blob(raw), expected, 'wrong addressed source object')
        if size is not None: same(len(raw), size, 'wrong addressed source size')
        retain(out/'used-source'/pin/path, raw)
        return raw
    def persist_helpers():
        report['helpers'] = []
        for pin, path, raw in helper_rows:
            retain(out/'used-source'/pin/path, raw)
            report['helpers'].append(dict(git=pin, path=path, blob=blob(raw), bytes=len(raw)))
    save()
    try:
        guard(); receiver_raw = addressed(args.source_revision, HERE+'faults.py')
        receiver_path = ROOT/HERE/'faults.py'
        same(receiver_path.read_bytes(), receiver_raw, 'executed receiver differs from producing Git source')
        watched[receiver_path] = (receiver_raw, regular(receiver_path))
        recipe = load('_installed_approval_recipe', PRODUCER, HERE+'installation.py')
        same([recipe.APPROVAL_GIT, recipe.APPROVAL_PATH], [APPROVAL, HERE+'approval.json'], 'producer selects another approval')
        names = ('installation', 'integrity', 'check'); absent = object()
        previous = {name: sys.modules.get(name, absent) for name in names}
        try:
            for name in names: sys.modules.pop(name, None)
            load('installation', OLD_HELPERS, BRIDGE+'installation.py')
            integrity = load('integrity', OLD_HELPERS, BRIDGE+'integrity.py')
            old = load('check', OLD_HELPERS, BRIDGE+'check.py')
        finally:
            for name, value in previous.items():
                if value is absent: sys.modules.pop(name, None)
                else: sys.modules[name] = value
        processes = load('_installed_approval_processes', args.source_revision, 'surface/tests/cross_layer/processes.py')
        persist_helpers()
        packet_raw = addressed(CONTRACT, HERE+'cases.json'); retain(out/'cases.json', packet_raw)
        packet = decode(packet_raw); inputs = packet['literal_inputs']
        oracles = {}
        for name, key in [('source', 'source_oracle'), ('bridge', 'bridge_oracle')]:
            row = inputs[key]; raw = addressed(row['git'], row['path'], row['blob'])
            retain(out/(name+'-oracle.json'), raw); oracles[name] = decode(raw)
        oracle = oracles['source']
        state = next(s for s in oracles['bridge']['source_oracle']['expected_states'] if s['id'] == 'A11')
        same(len(oracle['fixtures']['client.vive']), 53, 'not original Source53')
        client = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
        source_path = retain(out/'client.vive', client)
        provider_row = inputs['ordinary']
        provider = retain(out/'provider.vive', addressed(inputs['providers_git'], provider_row['path'], provider_row['blob']))
        artifact, record = args.artifact.absolute(), args.build_record.absolute()
        historical = inputs['artifact']
        for path, expected, size in [(artifact, historical['blob'], historical['bytes']), (record, historical['build_record_blob'], None)]:
            identity = regular(path); raw = path.read_bytes(); same(blob(raw), expected, 'wrong approved historical input')
            require(size is None or len(raw) == size, 'wrong historical artifact size'); watched[path] = (raw, identity)
        retain(out/'build-record.json', watched[record][0])
        report['historical_inputs'] = dict(artifact=str(artifact), build_record=str(record), **historical)
        approval, expected_profile, approval_raw = recipe.approved(ROOT)
        same(approval_raw, addressed(APPROVAL, HERE+'approval.json'), 'external production approval differs')
        same([approval['compiler_revision'], approval['member_count'], approval['source_bytes']],
             [packet['new_profile']['compiler_git'], 38, 369899], 'wrong refreshed inventory')
        if args.phase == 'prepare': installed, metadata = recipe.capture(ROOT, out)
        else:
            installed = out/'installation'; metadata = decode((installed/'manifest.json').read_bytes())
        for path in installed.iterdir(): retain(path, path.read_bytes())
        profile, bundle = (decode((installed/name).read_bytes()) for name in ('profile.json', 'bundle.json'))
        same(sorted(bundle), ['members', 'schema'], 'bundle envelope differs')
        same(bundle['schema'], 'vive-captured-bundle/1', 'bundle schema differs')
        recipe.verify_offered_profile(ROOT, profile); same(profile, expected_profile, 'production profile differs')
        same((installed/'approval.json').read_bytes(), approval_raw, 'offered production approval differs')
        bootstrap = approval['bootstrap']
        same((installed/'captured_loader.py').read_bytes(), addressed(bootstrap['git'], bootstrap['path'], bootstrap['blob'], bootstrap['bytes']), 'bootstrap differs')
        rows = {row['module']: row for row in approval['members']}
        same([row['module'] for row in bundle['members']], [row['module'] for row in approval['members']], 'bundle inventory/order differs')
        sources = {}
        for row in bundle['members']:
            same(sorted(row), ['module', 'source_b64'], 'bundle member fields differ')
            raw = base64.b64decode(row['source_b64'], validate=True); expected = rows[row['module']]
            same([blob(raw), len(raw)], [expected['blob'], expected['bytes']], 'bundle object differs from independent approval')
            sources[row['module']] = raw
        same(metadata, dict(profile_name=approval['profile_name'], installation=blob(recipe.canonical(expected_profile)),
            approval_git=APPROVAL, approval_path=HERE+'approval.json', approval_blob=blob(approval_raw),
            compiler_revision=approval['compiler_revision'], bootstrap_blob=bootstrap['blob'], member_count=38,
            source_bytes=369899, members=approval['members']), 'complete production manifest differs')
        report['production'] = metadata
        report['production_files'] = {path.name: dict(blob=blob(path.read_bytes()), bytes=path.stat().st_size)
                                      for path in installed.iterdir()}
        same(blob(sources[POLICY]), NEW_POLICY, 'new fixed policy differs')
        same(blob(sources[WORKER]), BASE_WORKER, 'unchanged production worker differs')
        variants = []; replacement_bytes = {}
        def variant(label, replacements, transformation):
            offered = deepcopy(profile); substitutions = []
            for name, raw, origin in replacements:
                actual = dict(module=name, blob=blob(raw), bytes=len(raw), source='variants/'+label+'/'+name.rsplit('.', 1)[-1]+'.py')
                retain(out/actual['source'], raw); replacement_bytes[(label, name)] = raw
                next(row for row in offered['members'] if row['module'] == name)['blob'] = actual['blob']
                substitutions.append(dict(base_origin=rows[name], replacement_origin=origin, actual=actual))
            identity = blob(recipe.canonical(offered)); require(identity != metadata['installation'], 'variant reused production identity')
            # Raw sources + offered rows are review material, not an encoded fault bundle.
            variants.append(dict(id=label, substitutions=substitutions, profile=offered,
                installation=identity, transformation=transformation))
        old_sources = {}
        for short, expected, size in OLD_MEMBERS:
            name = 'surface.compiler.'+short; path = 'surface/compiler/'+short+'.py'
            raw = addressed(OLD_COMPILER, path, expected, size); old_sources[name] = raw
            variant('AP01-'+short, [(name, raw, dict(git=OLD_COMPILER, path=path, blob=expected, bytes=size))],
                    'Only this compiler member is old; fixed new policy and other37 members are unchanged.')
        old_modules = old_sources['surface.compiler.modules']
        new_modules_blob = rows['surface.compiler.modules']['blob'].encode()
        require(sources[POLICY].count(new_modules_blob) == 1, 'policy compiler approval boundary is not unique')
        waived = sources[POLICY].replace(new_modules_blob, blob(old_modules).encode(), 1)
        variant('AP02-policy-self-approval', [
            ('surface.compiler.modules', old_modules, dict(git=OLD_COMPILER, path='surface/compiler/modules.py', blob=blob(old_modules), bytes=len(old_modules))),
            (POLICY, waived, dict(kind='trusted-test-transformation', base_blob=NEW_POLICY))],
            'Replace only fixed policy modules approval with old modules blob. Fixed external production authority remains unchanged; compare only, never encode or launch this offered installation.')
        marker = out/'AP03-hook.json'
        insertion = ("            source_modules.__loader__ = object()\n"
                     "            Path("+repr(str(marker))+").write_text('before-second-decode-loader-mutated\\n', encoding='utf-8')\n").encode()
        require(sources[WORKER].count(BOUNDARY.encode()) == 1, 'second-decode boundary is not unique')
        changed_worker = sources[WORKER].replace(BOUNDARY.encode(), insertion+BOUNDARY.encode(), 1)
        retain(out/'AP03-insertion.py.txt', insertion)
        variant('AP03-late-module-loader', [(WORKER, changed_worker, dict(kind='trusted-test-transformation', base_blob=BASE_WORKER))],
                dict(boundary=BOUNDARY, insertion_blob=blob(insertion), marker=str(marker),
                     action='Set source_modules.__loader__ to object() only, then record completed hook outside reply.'))
        proposal = dict(schema='vive-installed-refresh-approval-tests/1', source_revision=args.source_revision,
            python_optimize=sys.flags.optimize, contract_git=CONTRACT, producer_git=PRODUCER,
            production_approval_git=APPROVAL, production_approval_blob=blob(approval_raw),
            production_installation=metadata['installation'], production_files=report['production_files'], variants=variants,
            authority='Root approval for these exact test transformations/comparison only; not production approval or client authority')
        if args.phase == 'prepare':
            write(out/'proposed-test-approval.json', proposal)
            report.update(status='prepared-awaiting-external-test-approval', proposed_test=proposal,
                fault_bundles_encoded=False, worker_actors=0, queries=0)
            guard(); save(); return
        same(decode((out/'proposed-test-approval.json').read_bytes()), proposal, 'prepared proposal changed')
        retain(out/'proposed-test-approval.json', (out/'proposed-test-approval.json').read_bytes())
        external = args.test_approval.absolute()
        require(not external.is_relative_to(out), 'external approval cannot be offered proposal or bundle metadata')
        identity = regular(external); require(external.lstat().st_uid == os.getuid(), 'test approval must be task-owner controlled')
        external_raw = external.read_bytes(); same(decode(external_raw), proposal, 'external Root approval differs from exact proposed variants')
        watched[external] = (external_raw, identity); retain(out/'external-test-approval.json', external_raw)
        guard()
        # AP02 must fail fixed external authority, not worker/policy self-consistency.
        current = 'AP02-policy-self-approval'
        ap02 = next(row for row in variants if row['id'] == current)
        comparison = dict(id=current, phase='fixed-production-external-comparison', outcome='attempted',
            offered_installation=ap02['installation'], worker_launched=False, bundle_encoded=False)
        report['comparisons'].append(comparison); save()
        try: recipe.verify_offered_profile(ROOT, ap02['profile'])
        except ValueError as error:
            same(str(error), 'external-member-approval', 'AP02 wrong external refusal')
            comparison.update(outcome='rejected', reason=str(error), validated=True)
        else: raise RuntimeError('AP02 self-waiving profile passed fixed external approval')
        guard(); save()
        # Encoding follows explicit external test approval, never self-approval.
        installations = {}
        for row in variants:
            if row['id'] == 'AP02-policy-self-approval': continue
            fault_bundle = deepcopy(bundle)
            for substitution in row['substitutions']:
                name = substitution['actual']['module']; raw = replacement_bytes[(row['id'], name)]
                next(member for member in fault_bundle['members'] if member['module'] == name)['source_b64'] = base64.b64encode(raw).decode('ascii')
            directory = out/'variants'/row['id']
            for name, value in [('profile.json', row['profile']), ('bundle.json', fault_bundle)]:
                write(directory/name, value); retain(directory/name, (directory/name).read_bytes())
            installations[row['id']] = directory
        report['test_variants'] = dict(approval_blob=blob(external_raw), variants=variants,
            origin_rule='Changed worker/policy bytes have transformed test origin, not the base Git object identity.')
        require(not marker.exists(), 'late hook already used')
        selected = old.selection(oracle, state['select'])
        request = dict(schema='internal-captured-bridge-request/1', source=str(source_path), provider=str(provider),
            artifact=str(artifact), build_record=str(record), selection=deepcopy(selected))
        def invoke(label, selected_install, installation_id):
            nonlocal current
            current = label; guard(); directory = out/label; directory.mkdir()
            write(directory/'request.json', request); retain(directory/'request.json', (directory/'request.json').read_bytes())
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                str(installed/'captured_loader.py'), str(selected_install/'profile.json'),
                str(selected_install/'bundle.json'), str(directory/'request.json')]
            actor = dict(label=label, argv=argv, cwd=str(ROOT), environment=dict(LC_ALL='C', TZ='UTC'),
                outcome='attempted', installation=installation_id)
            report['actors'].append(actor); write(directory/'process.json', actor); save()
            try: process = processes.run_process(argv, cwd=ROOT, timeout=600, env=actor['environment'])
            except BaseException as error:
                for key in ('stdout', 'stderr'):
                    value = getattr(error, key, None) or b''
                    (directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
                actor.update(outcome=type(error).__name__); write(directory/'process.json', actor); save(); raise
            stdout, stderr = process.stdout.encode(), process.stderr.encode()
            (directory/'stdout.bin').write_bytes(stdout); (directory/'stderr.bin').write_bytes(stderr)
            actor.update(outcome='completed', returncode=process.returncode, stdout_bytes=len(stdout))
            write(directory/'process.json', actor); save()
            require(process.returncode == 0 and not stderr and stdout.endswith(b'\n') and stdout.count(b'\n') == 1 and len(stdout) <= 16384, 'process/timeout/frame refusal is not expected approval result')
            reply = decode(stdout); same(sorted(reply), sorted(packet['output_schemas']['success_outer']['keys']), 'outer fields differ')
            same([reply['status'], reply['installation'], reply['configured_members']], ['ok', installation_id, 38], 'wrong captured installation')
            runtime = reply['runtime']
            same([runtime[key] for key in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong isolated worker mode')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'duplicate loaded module')
            require(set(reply['loaded_members']) <= set(rows), 'unknown loaded member')
            guard(); return reply['result'], actor
        result, actor = invoke('A11-baseline', installed, metadata['installation'])
        same(sorted(result), sorted(packet['output_schemas']['success_inner']['keys']), 'baseline success incomplete')
        same([result['status'], result['query_admission'], result['core_admission'], result['public_basis']],
            ['collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False], 'baseline authority differs')
        old.verify_facts(result['facts'], state, oracle, str(source_path))
        expected = integrity.expected_dependencies(request, metadata, bundle, retained=False)
        expected['capture'] = dict(installation=metadata['installation'], compiler_revision=approval['compiler_revision'],
            member_count=38, source_bytes=369899, objects=sorted([[row['module'], row['blob']] for row in approval['members']]))
        integrity.verify_dependencies(result['dependencies'], expected); actor['validated'] = True; save()
        for row in variants:
            if row['id'] == 'AP02-policy-self-approval': continue
            result, actor = invoke(row['id'], installations[row['id']], row['installation'])
            reason = 'captured-module-identity' if row['id'] == 'AP03-late-module-loader' else 'captured-member-approval'
            same(result, dict(status='unavailable', reason=reason, core_admission='not-run'), 'wrong approval refusal or partial output')
            if row['id'] == 'AP03-late-module-loader':
                regular(marker); same(marker.read_bytes(), b'before-second-decode-loader-mutated\n', 'missing/wrong completed hook marker')
                report['completed_hook'] = dict(path=str(marker), blob=blob(marker.read_bytes()), boundary=BOUNDARY)
            actor['validated'] = True; save()
        same([actor['label'] for actor in report['actors']], report['plan'], 'incomplete five-worker plan')
        require(all(actor.get('validated') is True for actor in report['actors']), 'unvalidated worker')
        same(len(report['comparisons']), 1, 'wrong external-comparison count'); guard()
        report.update(status='passed-installed-refresh-AP01-AP02-AP03-with-A11-baseline', worker_actors=5,
            external_comparisons=1, timeout_accepted=False, native_application_outputs=False,
            query_count='Baseline reports two checked queries; AP03 completion marker proves late boundary. No independent inner-process counter; AP01 before-query attribution is reviewed worker source order.')
    except BaseException as error:
        report.update(status='failed', first_failure=dict(stage=current, type=type(error).__name__, message=str(error)))
        raise
    finally: save()


if __name__ == '__main__': main()
