#!/usr/bin/env python3
"""First REAL slice: source authority and four actual positive captures only."""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import types
import subprocess

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
HERE = 'surface/tests/context/focused-delivery/'
BRIDGE = 'surface/tests/context/captured-bridge/'
REFRESH = 'surface/tests/context/installed-refresh/'
REAL = '806630fe046d8da1bbfe7062134ff39ec0039b33'
PRESENTER = 'd0e8b2ae5a714f2f6d75d3985a842d0ca9dc5699'
STORE = '7e179e0dfdd5ab9f8fab12a3b0ca132c2285cf20'
PRODUCER = '9d512f819433c0e798ecc391c69c4c21acd275db'
APPROVAL = '63601a853ed65ed45521d780369a0ae8f788be77'
OLD = 'e53031890cf3d1091eb92e395b5bd0a898a0a84b'
PACKET = 'a36bd7337cf504500730355e71ad0d234a2e6f88'
PROCESS = '27800c1e6745f940e8da5b67ea48c8da7ce5cefa'
INSTALLATION = 'a57801d2cec8831db44bc567f965162e8f57142f'
ENV = {'LC_ALL': 'C', 'TZ': 'UTC'}
OPEN = ['source/profile authority faults', 'request/W binding faults', 'R01 Source rejection',
        'IO02 causal late FIFO', 'store capacity refusal', 'actual long-frame refusal']


def need(value, message):
    if not value:
        raise RuntimeError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')


def same(a, b, message):
    if type(a) is bytes or type(b) is bytes:
        need(type(a) is type(b) is bytes and a == b, message)
    else:
        need(canonical(a) == canonical(b), message)


def decode(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(_):
        raise RuntimeError('non-integer finite JSON')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                      parse_float=reject, parse_constant=reject)


def identity(path):
    need(path.resolve(strict=True) == path, 'redirected input')
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode), 'nonregular input')
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact', 'build-record', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--receiver-approval-git', required=True,
                        help='Trusted Root-selected independent approval commit, never a request field')
    args = parser.parse_args()
    out = args.output.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT / '.local') and not out.exists(),
         'use a fresh canonical owned ignored .local output')
    out.mkdir(mode=0o700)
    report = dict(status='running-first-slice', contract=REAL, source_revision=args.source_revision,
                  receiver_approval_git=args.receiver_approval_git, python_optimize=sys.flags.optimize,
                  argv=sys.argv, cwd=str(Path.cwd()),
                  actors=[], loaded_objects=[], first_failure=None, guards=[], captures=[],
                  open_REAL_controls=OPEN, limits='Four reused original states; two presentation paths '
                  'per capture, not eight workers. No full REAL pass, public basis/edit authority, '
                  'commit-time freshness, client Core admission, runtime/native/cost result.')
    watched, modules = {}, []
    stage = 'source-authority'
    def write(path, value):
        path.write_bytes(json.dumps(value, indent=2, sort_keys=True, allow_nan=False).encode() + b'\n')
    def save():
        write(out / 'report.json', report)
    def git(*options):
        done = subprocess.run(['git', *options], cwd=ROOT, capture_output=True, timeout=60)
        need(done.returncode == 0 and not done.stderr, 'Git source read failed')
        return done.stdout
    def retain(path, raw):
        need(not path.exists() and not path.is_symlink(), 'evidence overwrite')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        watched[path] = (raw, identity(path))
        return path
    def source(pin, path, expected=None):
        raw = git('show', pin + ':' + path)
        if expected is not None:
            same(blob(raw), expected, 'unapproved Git source object')
        saved = out / 'used-source' / pin / path
        if saved not in watched:
            retain(saved, raw)
        return raw
    def guard(label):
        same(git('rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git('status', '--porcelain', '--untracked-files=normal'), b'', 'dirty producing checkout')
        for path, (raw, info) in watched.items():
            same(identity(path), info, 'bound input identity changed')
            same(path.read_bytes(), raw, 'bound input bytes changed')
        report['guards'].append(label)
        save()
    def load(name, pin, path, expected=None):
        need(name not in sys.modules, 'module already loaded: ' + name)
        original = source(pin, path, expected)
        code = original
        module = types.ModuleType(name)
        module.__file__ = str(out / 'used-source' / pin / path)
        sys.modules[name] = module
        modules.append(name)
        exec(compile(code, 'git:' + pin + ':' + path, 'exec', dont_inherit=True,
                     optimize=sys.flags.optimize), module.__dict__)
        report['loaded_objects'].append(dict(module=name, git=pin, path=path,
            approved_blob=blob(original), executed_blob=blob(code), bytes=len(code)))
        return module
    save()
    try:
        need(re.fullmatch('[0-9a-f]{40}', args.source_revision) and
             re.fullmatch('[0-9a-f]{40}', args.receiver_approval_git), 'full trusted Git pins required')
        need(Path(__file__).resolve() == ROOT / HERE / 'check.py', 'promote/commit reviewed driver first')
        same(git('check-ignore', str(out.relative_to(ROOT))).strip(),
             str(out.relative_to(ROOT)).encode(), 'output must be ignored')
        guard('initial')
        # Root independently selects this approval commit after source freeze. It is not
        # accepted from a worker request or derived from an offered installation manifest.
        approved = decode(source(args.receiver_approval_git, HERE + 'receiver-approval.json'))
        same(approved['schema'], 'focused-real-receiver-source-approval/0', 'wrong receiver approval schema')
        same(approved['contract_revision'], REAL, 'wrong independently frozen composition contract')
        row = approved['receiver']
        same(row['path'], HERE + 'check.py', 'wrong approved receiver path')
        raw = source(row['git'], row['path'], row['blob'])
        same(len(raw), row['bytes'], 'wrong approved receiver byte count')
        same(Path(__file__).read_bytes(), raw, 'running receiver differs from separate Root approval')
        same(git('show', args.source_revision + ':' + row['path']), raw, 'receiver is not Git-bound')
        watched[Path(__file__).resolve()] = (raw, identity(Path(__file__).resolve()))
        report['receiver_approval'] = approved
        retain(out / 'REAL.md', source(REAL, HERE + 'REAL.md'))
        pa = decode(source(PRESENTER, HERE + 'presenter-approval.json',
                           '79917034dd7d60e2fb531b340efd4c9283f8649e'))
        sa = decode(source(STORE, HERE + 'store-approval.json'))
        same(pa['schema'], 'focused-presenter-source-approval/0', 'wrong presenter approval')
        same(sa['schema'], 'focused-store-source-approval/0', 'wrong store approval')
        same(sa['dependency_approval'], dict(git=PRESENTER, path=HERE + 'presenter-approval.json'),
             'store lacks exact presenter dependency approval')
        expected = {'surface.tools.custody_format': '96b86103cce856ae6860ed24e6e19d398914dcd2',
                    'surface.tools.focused_delivery': 'be91851cc95742f6e287311d668905ac38666c84',
                    'surface.tools.focused_store': '754087fc35190a05348d809ad4ab9d8035a57fbf'}
        offered = {r['path'][:-3].replace('/', '.'): r for r in [*pa['modules'], sa['module']]}
        same({name: r['blob'] for name, r in offered.items()}, expected, 'wrong approved presentation closure')
        need(not any(n == 'surface' or n.startswith('surface.') for n in sys.modules),
             'mutable Surface module already imported')
        for name in ('surface', 'surface.tools'):
            module = types.ModuleType(name)
            module.__path__ = []
            sys.modules[name] = module
            modules.append(name)
            if '.' in name:
                sys.modules['surface'].tools = module
        loaded = {}
        for name in expected:
            row = offered[name]
            raw = source(row['git'], row['path'], row['blob'])
            same(len(raw), row['bytes'], 'presentation source size differs')
            loaded[name] = load(name, row['git'], row['path'], row['blob'])
            setattr(sys.modules['surface.tools'], name.rsplit('.', 1)[1], loaded[name])
        codec, delivery, storage = [loaded[n] for n in expected]
        recipe = load('_focused_recipe', PRODUCER, REFRESH + 'installation.py',
                      'c19b20325e177cc27f5d18b14091d72db56a34dd')
        same(recipe.APPROVAL_GIT, APPROVAL, 'producer does not select fixed external worker approval')
        installation, metadata = recipe.capture(ROOT, out)
        approval, profile, approval_raw = recipe.approved(ROOT)
        same((installation / 'approval.json').read_bytes(), approval_raw, 'offered worker approval differs')
        actual_profile = decode((installation / 'profile.json').read_bytes())
        recipe.verify_offered_profile(ROOT, actual_profile)
        same(actual_profile, profile, 'worker profile differs from external approval')
        same(metadata['installation'], INSTALLATION, 'wrong approved38 installation')
        bundle = decode((installation / 'bundle.json').read_bytes())
        same([r['module'] for r in bundle['members']], [r['module'] for r in approval['members']],
             'wrong complete captured member inventory')
        for supplied, approved_row in zip(bundle['members'], approval['members']):
            raw = base64.b64decode(supplied['source_b64'], validate=True)
            same((blob(raw), len(raw)), (approved_row['blob'], approved_row['bytes']), 'wrong captured member')
        bootstrap = approval['bootstrap']
        same(blob((installation / 'captured_loader.py').read_bytes()), bootstrap['blob'], 'wrong bootstrap')
        for path in installation.iterdir():
            watched[path] = (path.read_bytes(), identity(path))
        report.update(installation=metadata, presenter_approval=pa, store_approval=sa)
        # Historical receiver imports use bare helper names. Bind those exact Git
        # sources temporarily; never add a checkout directory to sys.path.
        for name, path, expected_blob in [
            ('installation', BRIDGE + 'installation.py', 'acf3529cd917c72879995d9fe8833c22206d101e'),
            ('integrity', BRIDGE + 'integrity.py', 'ed923f92c103f19643a0d3a0dd351e00a614a499'),
            ('check', BRIDGE + 'check.py', 'b2fd7ff420257aaaebe1c5de85872fa0126225d2')]:
            load(name, OLD, path, expected_blob)
        integrity, old = sys.modules['integrity'], sys.modules['check']
        process_path = 'surface/tests/cross_layer/processes.py'
        process = load('_focused_process', PROCESS, process_path,
                       '068764492394d721521cdf14211d2a74af07c828')
        packet = decode(source(PACKET, REFRESH + 'cases.json'))
        inputs = packet['literal_inputs']
        def oracle(key):
            row = inputs[key]
            return decode(source(row['git'], row['path'], row['blob']))
        source_oracle, bridge_oracle = oracle('source_oracle'), oracle('bridge_oracle')
        states = {r['id']: r for r in bridge_oracle['source_oracle']['expected_states']}
        literal = source_oracle['fixtures']['client.vive']
        same(len(literal), 53, 'wrong original Source53')
        providers = {}
        for kind in ('ordinary', 'retained'):
            row = inputs[kind]
            raw = source(inputs['providers_git'], row['path'], row['blob'])
            providers[kind] = retain(out / 'providers' / (kind + '.vive'), raw)
        artifact, record = args.artifact.absolute(), args.build_record.absolute()
        for path, expected_blob in [(artifact, inputs['artifact']['blob']),
                                    (record, inputs['artifact']['build_record_blob'])]:
            info = identity(path)
            raw = path.read_bytes()
            same(blob(raw), expected_blob, 'wrong historical approved query input')
            watched[path] = (raw, info)
        same(len(watched[artifact][0]), inputs['artifact']['bytes'], 'wrong historical ELF size')
        retain(out / 'build-record.json', watched[record][0])
        anchors = [('A04', 'ordinary'), ('A09', 'ordinary'), ('A01', 'ordinary'), ('A11', 'retained')]
        for state_id, kind in anchors:
            stage = state_id + '-' + kind
            directory = out / stage
            directory.mkdir()
            source_path = retain(directory / 'client.vive', ('\n'.join(literal) + '\n').encode())
            request = dict(schema='internal-captured-bridge-request/1', source=str(source_path),
                provider=str(providers[kind]), artifact=str(artifact), build_record=str(record),
                selection=old.selection(source_oracle, states[state_id]['select']))
            request_bytes = canonical(request) + b'\n'
            request_path = retain(directory / 'request.json', request_bytes)
            expected_dependencies = integrity.expected_dependencies(request, metadata, bundle, kind == 'retained')
            expected_dependencies['capture'].update(compiler_revision=approval['compiler_revision'],
                member_count=approval['member_count'], source_bytes=approval['source_bytes'])
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                    str(installation / 'captured_loader.py'), str(installation / 'profile.json'),
                    str(installation / 'bundle.json'), str(request_path)]
            actor = dict(label=stage, argv=argv, cwd=str(ROOT), environment=ENV, outcome='attempted')
            report['actors'].append(actor)
            guard('before-' + stage)
            try:
                result = process.run_process(argv, cwd=ROOT, env=ENV, timeout=300, binary=True)
            except BaseException as error:
                for channel in ('stdout', 'stderr'):
                    raw = getattr(error, channel, b'') or b''
                    retain(directory / (channel + '.bin'), raw if type(raw) is bytes else raw.encode())
                actor.update(outcome=type(error).__name__)
                save()
                raise
            W, stderr = result.stdout, result.stderr
            retain(directory / 'W.jsonl', W)
            retain(directory / 'stderr.bin', stderr)
            actor.update(outcome='completed', returncode=result.returncode, stdout_bytes=len(W),
                         stdout_blob=blob(W), stderr_bytes=len(stderr))
            save()
            need(result.returncode == 0 and not stderr and 0 < len(W) <= 16384 and
                 W.endswith(b'\n') and W.count(b'\n') == 1, 'worker process/full outer frame failed')
            same(request_path.read_bytes(), request_bytes, 'sent request changed')
            same(decode(request_bytes), request, 'validated request correspondence changed')
            reply = decode(W)
            same(sorted(reply), ['configured_members', 'installation', 'loaded_members', 'result', 'runtime', 'status'],
                 'incomplete/unexpected full outer schema')
            same((reply['status'], reply['installation'], reply['configured_members']),
                 ('ok', INSTALLATION, 38), 'wrong actual approved worker')
            members = [r['module'] for r in approval['members']]
            need(type(reply['loaded_members']) is list and
                 all(type(n) is str and n in members for n in reply['loaded_members']), 'unknown loaded member')
            same(reply['loaded_members'], sorted(set(reply['loaded_members'])), 'duplicate/unordered loaded inventory')
            runtime = reply['runtime']
            same(sorted(runtime), sorted(['implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode',
                'optimize', 'flags', 'xoptions', 'import_paths', 'warnoptions', 'filesystem_encoding']), 'runtime keys changed')
            same([runtime[k] for k in ('implementation', 'version', 'isolated', 'no_site', 'dont_write_bytecode', 'optimize')],
                 [sys.implementation.name, list(sys.version_info[:3]), 1, 1, 1, sys.flags.optimize], 'wrong isolated runtime')
            same([runtime['flags'][k] for k in ('isolated', 'no_site', 'no_user_site', 'dont_write_bytecode',
                'ignore_environment', 'safe_path', 'optimize')], [1, 1, 1, 1, 1, True, sys.flags.optimize], 'wrong runtime flags')
            same((runtime['xoptions'], runtime['warnoptions']), ({}, []), 'unrequested startup options')
            need(type(runtime['import_paths']) is list and all(type(p) is str and Path(p).is_absolute()
                 for p in runtime['import_paths']), 'nonisolated runtime paths')
            observed = reply['result']
            same(sorted(observed), ['core_admission', 'dependencies', 'facts', 'public_basis', 'query_admission', 'status'],
                 'partial/unexpected full bridge result')
            same((observed['status'], observed['query_admission'], observed['core_admission'], observed['public_basis']),
                 ('collected-internal-captured-bridge', 'checked-provider-observations', 'not-run', False), 'wrong observation status')
            old.verify_facts(observed['facts'], states[state_id], source_oracle, str(source_path))
            integrity.verify_dependencies(observed['dependencies'], expected_dependencies)
            guard('admitted-' + stage)
            expanded = delivery.expanded(W)
            same(expanded, W, 'expanded changed original bytes')
            retain(directory / 'expanded.jsonl', expanded)
            prepared = delivery.prepare(deepcopy(request), deepcopy(reply), W, deepcopy(pa['presenter']))
            same(codec.decode(decode(prepared.focus)['facts']), observed['facts'], 'focused lost full original facts')
            with storage.FileStore(directory / 'store', create=True) as store:
                retain(directory / 'catalog-before.json', (directory / 'store/snapshot.json').read_bytes())
                focused = delivery.publish(prepared, store)
                publication = dict(status=store.durability_status, confirmed=store.durability_confirmed,
                                   error=store.durability_error, cleanup_error=store.cleanup_error)
                retain(directory / 'catalog-after.json', (directory / 'store/snapshot.json').read_bytes())
            retain(directory / 'F.jsonl', focused)
            retain(directory / 'R.jsonl', prepared.receipt)
            body = decode(prepared.receipt)
            same(body['request'], request, 'receipt lost original exact validated request')
            same(body['reply'], reply, 'receipt lost full original reply')
            with storage.FileStore(directory / 'store') as reopened:
                same(delivery.lookup(prepared.reference, reopened), prepared.receipt, 'reopened receipt differs')
                same(delivery.original(body['original_wire'], reopened), W, 'reopened original wire differs')
                reopen = dict(status=reopened.durability_status, confirmed=reopened.durability_confirmed)
            report['captures'].append(dict(state=state_id, provider=kind, request_blob=blob(request_bytes),
                W_blob=blob(W), F_blob=blob(focused), R_blob=blob(prepared.receipt), reference=prepared.reference,
                publication=publication, reopen=reopen, presentation_paths=['explicit-expanded', 'explicit-focused']))
            actor['validated'] = True
            guard('delivered-' + stage)
        same(len(report['actors']), 4, 'not exactly four actual worker captures')
        same(len(report['captures']), 4, 'incomplete four-anchor slice')
        report.update(status='passed-first-slice-authority-and-four-anchors-only', real_gate='incomplete',
                      positive_captures=4, presentation_paths=8, checked_queries_worker_reported=8)
        guard('final')
    except BaseException as error:
        report.update(status='failed-first-slice', first_failure=dict(stage=stage, type=type(error).__name__, message=str(error)))
        try:
            guard('failure-final')
        except BaseException as guard_error:
            report['final_guard_error'] = dict(type=type(guard_error).__name__, message=str(guard_error))
        save()
        raise
    finally:
        for name in reversed(modules):
            sys.modules.pop(name, None)
        save()
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
