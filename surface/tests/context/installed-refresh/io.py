"""UNRUN draft: installed-refresh A11 baseline and only IO01/IO02.

Prepare freezes a path-bound trusted test worker; run needs external Root approval
before encoding its bundle. Production profile/approval stay unchanged.
"""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE = 'surface/tests/context/installed-refresh/'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
CONTRACT = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
OLD = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
BRIDGE = 'surface/tests/context/captured-bridge/'
WORKER = 'surface.tools.worker'
BASE_WORKER = '1dc13e068d04025d73474296b9f4ab03b3068e45'
BOUNDARY = "            current = _decode(query, request['provider'], anchor, limits)\n"


def require(value, message):
    if not value: raise RuntimeError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def same(actual, expected, message):
    if type(actual) is bytes or type(expected) is bytes:
        require(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
    else: require(canonical(actual) == canonical(expected), message)


def decode(raw):
    def pairs(rows):
        value = {}
        for key, item in rows:
            require(key not in value, 'duplicate JSON key'); value[key] = item
        return value
    def refuse(_): raise RuntimeError('outside finite all-integer JSON profile')
    return json.loads(raw.decode(), object_pairs_hook=pairs, parse_float=refuse, parse_constant=refuse)


def write(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode()+b'\n')


def regular(path):
    info = path.lstat()
    require(path.resolve(strict=True) == path and stat.S_ISREG(info.st_mode), 'redirected/nonregular input')
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]


def fifo(path):
    info = path.lstat()
    require(path.resolve(strict=True) == path and stat.S_ISFIFO(info.st_mode), 'controlled Source is not FIFO')
    return dict(device=info.st_dev, inode=info.st_ino, kind='FIFO', mode=stat.S_IMODE(info.st_mode))


def hook(source, marker):
    """Only inserted BEFORE the second decode; paths are frozen into test code."""
    code = [
        'fifo_source = Path('+repr(str(source))+')',
        'fifo_marker = Path('+repr(str(marker))+')',
        "_require(not fifo_marker.exists(), 'io-hook-precondition')",
        "_require(stat.S_ISREG(fifo_source.lstat().st_mode), 'io-hook-precondition')",
        'fifo_source.unlink()',
        'os.mkfifo(fifo_source, 0o600)',
        'fifo_info = fifo_source.lstat()',
        "_require(stat.S_ISFIFO(fifo_info.st_mode), 'io-hook-precondition')",
        "fifo_marker.write_text(json.dumps(dict(stage='before-second-decode',kind='FIFO',device=fifo_info.st_dev,inode=fifo_info.st_ino)), encoding='utf-8')",
    ]
    return ''.join('            '+line+'\n' for line in code).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('prepare', 'run'))
    parser.add_argument('--source-revision', required=True)
    for name in ('artifact', 'build-record', 'output'): parser.add_argument('--'+name, required=True, type=Path)
    parser.add_argument('--test-approval', type=Path, help='Root-reviewed regular JSON outside output; mandatory for run')
    args = parser.parse_args(); out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT/HERE/'io.py', 'promote and commit reviewed receiver first')
    require(re.fullmatch('[0-9a-f]{40}', args.source_revision) is not None, 'full producing revision required')
    require(out.resolve() == out and out.is_relative_to(ROOT/'.local') and out != ROOT/'.local', 'canonical ignored task output required')
    if args.phase == 'prepare':
        require(not out.exists() and args.test_approval is None, 'prepare needs new output and no approval'); out.mkdir(mode=0o700)
    else: require(out.is_dir() and args.test_approval is not None and not (out/'report.json').exists(), 'run once with prepared output and external approval')
    watched = {}; current = 'setup'
    report = dict(status='preparing' if args.phase == 'prepare' else 'running', source_revision=args.source_revision,
        producer_revision=PRODUCER, approval_revision=APPROVAL, contract_revision=CONTRACT,
        python_optimize=sys.flags.optimize, argv=sys.argv, actors=[], helpers=[], first_failure=None,
        scope=['A11-baseline', 'IO01-initial-FIFO', 'IO02-late-FIFO'],
        limits='Three finite fresh workers only; historical query/build assertion, trusted bootstrap/Python/stdlib/filesystem. No timing, global deadline, public facts/edit or client runtime claim.')
    report_path = out/('prepare.json' if args.phase == 'prepare' else 'report.json')
    def save(): write(report_path, report)
    def git(*words):
        result = subprocess.run(['git', *words], cwd=ROOT, capture_output=True, timeout=60, check=True)
        require(not result.stderr, 'Git source read diagnostics'); return result.stdout
    def guard():
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        require(not git('status', '--porcelain', '--untracked-files=normal'), 'dirty producing checkout')
        for path, (raw, identity) in watched.items():
            same(regular(path), identity, 'bound input identity changed'); same(path.read_bytes(), raw, 'bound bytes changed')
    def retain(path, raw):
        if path.exists(): same(path.read_bytes(), raw, 'prepared evidence differs')
        else: path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
        watched[path] = (raw, regular(path)); return path
    def source(pin, path):
        raw = git('show', pin+':'+path); retain(out/'used-source'/pin/path, raw)
        report['helpers'].append(dict(git=pin, path=path, blob=blob(raw), bytes=len(raw))); return raw
    def load(name, pin, path):
        require(name not in sys.modules, 'helper already loaded'); module = types.ModuleType(name); module.__file__ = str(ROOT/path); sys.modules[name] = module
        exec(compile(source(pin, path), 'git:'+pin+':'+path, 'exec', dont_inherit=True, optimize=sys.flags.optimize), module.__dict__); return module
    save()
    try:
        guard(); source(args.source_revision, HERE+'io.py')
        recipe = load('_installed_io_recipe', PRODUCER, HERE+'installation.py')
        same([recipe.APPROVAL_GIT, recipe.APPROVAL_PATH], [APPROVAL, HERE+'approval.json'], 'producer selects another approval')
        # Reuse only exact frozen pure expected-facts/dependency helpers.
        names = ('installation', 'integrity', 'check'); absent = object(); previous = {n: sys.modules.get(n, absent) for n in names}
        try:
            for name in names: sys.modules.pop(name, None)
            load('installation', OLD, BRIDGE+'installation.py'); integrity = load('integrity', OLD, BRIDGE+'integrity.py'); old = load('check', OLD, BRIDGE+'check.py')
        finally:
            for name, value in previous.items():
                if value is absent: sys.modules.pop(name, None)
                else: sys.modules[name] = value
        processes = load('_installed_io_processes', args.source_revision, 'surface/tests/cross_layer/processes.py')
        packet_raw = git('show', CONTRACT+':'+HERE+'cases.json'); retain(out/'cases.json', packet_raw); packet = decode(packet_raw); inputs = packet['literal_inputs']
        oracles = {}
        for name, key in [('source', 'source_oracle'), ('bridge', 'bridge_oracle')]:
            row = inputs[key]; raw = git('show', row['git']+':'+row['path']); same(blob(raw), row['blob'], 'wrong literal oracle'); retain(out/(name+'-oracle.json'), raw); oracles[name] = decode(raw)
        oracle, bridge = oracles['source'], oracles['bridge']; state = next(s for s in bridge['source_oracle']['expected_states'] if s['id'] == 'A11')
        same(len(oracle['fixtures']['client.vive']), 53, 'not original Source53'); client = ('\n'.join(oracle['fixtures']['client.vive'])+'\n').encode()
        retain(out/'original-client.vive', client)
        provider_row = inputs['ordinary']; raw = git('show', inputs['providers_git']+':'+provider_row['path']); same(blob(raw), provider_row['blob'], 'wrong actual ordinary provider')
        provider = retain(out/'provider.vive', raw)
        artifact, record = args.artifact.absolute(), args.build_record.absolute(); approval_artifact = inputs['artifact']
        for path, expected, size in [(artifact, approval_artifact['blob'], approval_artifact['bytes']), (record, approval_artifact['build_record_blob'], None)]:
            identity = regular(path); raw = path.read_bytes(); same(blob(raw), expected, 'wrong approved historical input'); require(size is None or len(raw) == size, 'wrong artifact size'); watched[path] = (raw, identity)
        retain(out/'build-record.json', watched[record][0]); report['historical_inputs'] = dict(artifact=str(artifact), build_record=str(record), **approval_artifact)
        approval, expected_profile, approval_raw = recipe.approved(ROOT)
        same(approval_raw, git('show', APPROVAL+':'+HERE+'approval.json'), 'external approval differs')
        same([approval['compiler_revision'], approval['member_count'], approval['source_bytes']], [packet['new_profile']['compiler_git'], 38, 369899], 'wrong refreshed installation inventory')
        if args.phase == 'prepare': installed, metadata = recipe.capture(ROOT, out)
        else:
            installed = out/'installation'; metadata = decode((installed/'manifest.json').read_bytes())
        for path in installed.iterdir(): retain(path, path.read_bytes())
        profile, bundle = (decode((installed/name).read_bytes()) for name in ('profile.json', 'bundle.json'))
        recipe.verify_offered_profile(ROOT, profile); same(profile, expected_profile, 'production profile differs')
        same((installed/'approval.json').read_bytes(), approval_raw, 'offered production approval differs')
        same((installed/'captured_loader.py').read_bytes(), git('show', approval['bootstrap']['git']+':'+approval['bootstrap']['path']), 'bootstrap differs')
        rows = {r['module']: r for r in approval['members']}
        same([r['module'] for r in bundle['members']], [r['module'] for r in approval['members']], 'bundle inventory/order differs')
        for row in bundle['members']:
            raw = base64.b64decode(row['source_b64'], validate=True); expected = rows[row['module']]
            same([blob(raw), len(raw)], [expected['blob'], expected['bytes']], 'bundle object differs from independent approval')
        same(metadata, dict(profile_name=approval['profile_name'], installation=blob(recipe.canonical(expected_profile)),
            approval_git=APPROVAL, approval_path=HERE+'approval.json', approval_blob=blob(approval_raw), compiler_revision=approval['compiler_revision'],
            bootstrap_blob=approval['bootstrap']['blob'], member_count=38, source_bytes=369899, members=approval['members']), 'complete production manifest differs')
        report['production'] = metadata
        late_source, marker = out/'late-source/client.vive', out/'late-source/fifo-hook.json'
        initial_source = out/'initial-source/client.vive'; variant = out/'test-variant'
        base_worker = base64.b64decode(next(r for r in bundle['members'] if r['module'] == WORKER)['source_b64'], validate=True)
        same(blob(base_worker), BASE_WORKER, 'wrong unchanged production worker'); require(base_worker.count(BOUNDARY.encode()) == 1, 'second-decode boundary is not unique')
        inserted = hook(late_source, marker); modified = base_worker.replace(BOUNDARY.encode(), inserted+BOUNDARY.encode(), 1)
        proposal = dict(schema='vive-installed-refresh-io-test-approval/1', test='IO02-before-second-decode-FIFO',
            source_revision=args.source_revision, python_optimize=sys.flags.optimize, production_approval_git=APPROVAL, production_approval_blob=blob(approval_raw),
            production_installation=metadata['installation'], base_worker_blob=BASE_WORKER, test_worker_blob=blob(modified), test_worker_bytes=len(modified),
            boundary=BOUNDARY, insertion_blob=blob(inserted), source=str(late_source), marker=str(marker),
            authority='Explicit Root approval of this test variant only; not production approval or client authority')
        if args.phase == 'prepare':
            late_source.parent.mkdir(); late_source.write_bytes(client); initial_source.parent.mkdir(); variant.mkdir()
            retain(variant/'worker.py', modified); retain(variant/'insertion.py.txt', inserted); write(out/'proposed-test-approval.json', proposal)
            report.update(status='prepared-awaiting-external-test-approval', production=metadata, proposed_test=proposal,
                test_bundle_encoded=False, worker_actors=0, queries=0)
            guard(); save(); return
        same(decode((out/'proposed-test-approval.json').read_bytes()), proposal, 'prepared proposal changed')
        retain(out/'proposed-test-approval.json', (out/'proposed-test-approval.json').read_bytes())
        same((variant/'worker.py').read_bytes(), modified, 'prepared worker transformation differs'); same((variant/'insertion.py.txt').read_bytes(), inserted, 'prepared hook differs')
        retain(variant/'worker.py', modified); retain(variant/'insertion.py.txt', inserted)
        external = args.test_approval.absolute(); require(not external.is_relative_to(out), 'external approval cannot be offered proposal or bundle metadata')
        external_identity = regular(external); require(external.lstat().st_uid == os.getuid(), 'test approval must be task-owner controlled')
        external_raw = external.read_bytes(); same(decode(external_raw), proposal, 'external Root approval differs from exact proposed test variant')
        watched[external] = (external_raw, external_identity); retain(out/'external-test-approval.json', external_raw)
        # Only now encode the fault bundle; production approvals are unchanged.
        fault_profile = deepcopy(profile); fault_bundle = deepcopy(bundle)
        next(r for r in fault_profile['members'] if r['module'] == WORKER)['blob'] = proposal['test_worker_blob']
        next(r for r in fault_bundle['members'] if r['module'] == WORKER)['source_b64'] = base64.b64encode(modified).decode('ascii')
        fault_id = blob(recipe.canonical(fault_profile)); require(fault_id != metadata['installation'], 'test installation reused production identity')
        for name, value in [('profile.json', fault_profile), ('bundle.json', fault_bundle)]: write(variant/name, value); retain(variant/name, (variant/name).read_bytes())
        report['test_variant'] = dict(installation=fault_id, worker_blob=blob(modified), worker_bytes=len(modified),
            base_origin=rows[WORKER], source='test-variant/worker.py', approval_blob=blob(external_raw),
            classification='approved transformed test bytes; no eff28 Git-origin claim for changed worker')
        require(not marker.exists() and not initial_source.exists(), 'FIFO controls already used')
        same(late_source.read_bytes(), client, 'late Source differs before positive baseline'); late_identity = regular(late_source)
        report['late_regular_before'] = dict(identity=late_identity, bytes=len(client), blob=blob(client))
        selected = old.selection(oracle, state['select']); report['plan'] = ['A11-baseline', 'IO01-initial-FIFO', 'IO02-late-FIFO']; save()
        def invoke(label, source_path, selected_install, installation_id):
            nonlocal current
            current = label; guard(); directory = out/label; directory.mkdir()
            request = dict(schema='internal-captured-bridge-request/1', source=str(source_path), provider=str(provider), artifact=str(artifact), build_record=str(record), selection=deepcopy(selected))
            write(directory/'request.json', request); retain(directory/'request.json', (directory/'request.json').read_bytes())
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []), str(installed/'captured_loader.py'),
                    str(selected_install/'profile.json'), str(selected_install/'bundle.json'), str(directory/'request.json')]
            actor = dict(label=label, argv=argv, cwd=str(ROOT), environment=dict(LC_ALL='C', TZ='UTC'), outcome='attempted', installation=installation_id)
            report['actors'].append(actor); write(directory/'process.json', actor); save()
            try: process = processes.run_process(argv, cwd=ROOT, timeout=600, env=actor['environment'])
            except BaseException as error:
                for key in ('stdout', 'stderr'):
                    value = getattr(error, key, None) or b''; (directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
                actor.update(outcome=type(error).__name__); write(directory/'process.json', actor); save(); raise
            stdout, stderr = process.stdout.encode(), process.stderr.encode(); (directory/'stdout.bin').write_bytes(stdout); (directory/'stderr.bin').write_bytes(stderr)
            actor.update(outcome='completed', returncode=process.returncode, stdout_bytes=len(stdout)); write(directory/'process.json', actor); save()
            require(process.returncode == 0 and not stderr and stdout.endswith(b'\n') and stdout.count(b'\n') == 1 and len(stdout) <= 16384, 'process/timeout/frame refusal is not expected IO result')
            reply = decode(stdout); same(sorted(reply), sorted(packet['output_schemas']['success_outer']['keys']), 'outer fields differ')
            same([reply['status'], reply['installation'], reply['configured_members']], ['ok', installation_id, 38], 'wrong captured installation')
            runtime = reply['runtime']; same([runtime[k] for k in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong isolated worker mode')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'duplicate loaded module'); require(set(reply['loaded_members']) <= set(rows), 'unknown loaded member')
            guard(); return reply['result'], request, actor
        result, request, actor = invoke('A11-baseline', late_source, installed, metadata['installation'])
        same(sorted(result), sorted(packet['output_schemas']['success_inner']['keys']), 'baseline success incomplete')
        same([result['status'], result['query_admission'], result['core_admission'], result['public_basis']],
             ['collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False], 'baseline authority differs')
        old.verify_facts(result['facts'], state, oracle, str(late_source))
        expected = integrity.expected_dependencies(request, metadata, bundle, retained=False)
        expected['capture'] = dict(installation=metadata['installation'], compiler_revision=approval['compiler_revision'], member_count=38, source_bytes=369899,
            objects=sorted([[r['module'], r['blob']] for r in approval['members']]))
        integrity.verify_dependencies(result['dependencies'], expected); same(regular(late_source), late_identity, 'baseline touched Source'); same(late_source.read_bytes(), client, 'baseline edited Source')
        actor['validated'] = True; save()
        os.mkfifo(initial_source, 0o600); initial_identity = fifo(initial_source); report['initial_fifo_before'] = initial_identity; save()
        result, _, actor = invoke('IO01-initial-FIFO', initial_source, installed, metadata['installation'])
        same(sorted(result), ['core_admission', 'diagnostic', 'status'], 'initial FIFO leaked partial output')
        same([result['status'], result['core_admission']], ['source-rejected', 'not-run'], 'initial FIFO was not Source rejection')
        diagnostic = result['diagnostic']; require({'code', 'message', 'line', 'column'} <= set(diagnostic) <= {'code', 'message', 'line', 'column', 'source'}, 'Diagnostic.record shape differs')
        same(diagnostic['code'], 'S_IMPORT', 'wrong captured Graph FIFO rejection'); require(type(diagnostic['message']) is str and all(type(diagnostic[k]) is int and diagnostic[k] > 0 for k in ('line', 'column')), 'unlocated Source rejection')
        same(fifo(initial_source), initial_identity, 'initial FIFO changed'); actor['validated'] = True; save()
        same(regular(late_source), late_identity, 'late Source changed before controlled hook'); same(late_source.read_bytes(), client, 'late Source differs')
        result, _, actor = invoke('IO02-late-FIFO', late_source, variant, fault_id)
        same(result, dict(status='unavailable', reason='source-changed', core_admission='not-run'), 'late FIFO did not reach exact freshness refusal')
        late_fifo = fifo(late_source); regular(marker); completed = decode(marker.read_bytes())
        same(completed, dict(stage='before-second-decode', kind='FIFO', device=late_fifo['device'], inode=late_fifo['inode']), 'missing/wrong completed causal hook marker')
        report['late_fifo_after'] = late_fifo; report['completed_hook'] = completed; actor['validated'] = True
        same([a['label'] for a in report['actors']], report['plan'], 'incomplete three-worker plan'); guard()
        report.update(status='passed-installed-refresh-IO01-IO02-with-A11-baseline', worker_actors=3,
            baseline_checked_queries_worker_reported=2, late_queries='no independent inner-process observer; source-changed follows final-query code path',
            no_timeout_accepted=True, no_native_outputs=True)
    except BaseException as error:
        report.update(status='failed', first_failure=dict(stage=current, type=type(error).__name__, message=str(error))); raise
    finally: save()


if __name__ == '__main__': main()
