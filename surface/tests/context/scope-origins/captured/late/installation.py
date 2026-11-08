# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Four fixed late-origin recipes; source review permits no encoding/launch.

The variant argument belongs to the trusted installer, never the six-key worker
request. No offered map can select a worker, policy, approval or Git revision.
The healthy29/cac and three-variant recipes remain separate and unchanged.
"""
import base64
import hashlib
import json
from pathlib import Path
import subprocess

PREFIX = 'surface/tests/context/scope-origins/captured/'
BASELINE = dict(git='29ceb84e8f7352fdcfb1dfd5069b660d1dec589c',
                path=PREFIX + 'approval.json', bytes=15970,
                blob='86beba47be8d0527f4b827c1cded92b6558d9323')
VARIANTS = {
    'N06-source-bytes': dict(
        approval_git='23c9f66b4237e64ac6c9a5e656c83f2f555ab9bb',
        approval_path=PREFIX + 'late/approvals/N06-source-bytes.json',
        approval_bytes=16164, approval_blob='2f1c8231835db699b4eeb24241303c20e1f0a5b9',
        worker_git='40df5d9847f2d86a39e852ae83b87d438ae4c8e2',
        worker_path=PREFIX + 'late/worker_source_bytes.py',
        worker_bytes=19256, worker_blob='9758dc771fad17788fb6eacd1cd0cdb157d5be16',
        source_bytes=498070),
    'N07-import-retarget': dict(
        approval_git='ea37915d1f62213984a6351b60bbc68a02293a6b',
        approval_path=PREFIX + 'late/approvals/N07-import-retarget.json',
        approval_bytes=16170, approval_blob='1f2749101c30a889f1100f75e1482390ee19a282',
        worker_git='47a656d1a7f6f5f807fd916c93ddba37c35b45bc',
        worker_path=PREFIX + 'late/worker_import_retarget.py',
        worker_bytes=22800, worker_blob='8889adf55f486bfe8a4fab95a7a723018b033cb7',
        source_bytes=501614),
    'N09-late-module-loader': dict(
        approval_git='c99a6667a9d8578034ad5f06dc14fe30e5b75cf7',
        approval_path=PREFIX + 'late/approvals/N09-late-module-loader.json',
        approval_bytes=16171, approval_blob='af9b60a8ab037a2a7b43f7dedb329febe9f1ea02',
        worker_git='297b0ccb19ec32a02346f43b2ea721fc112cc207',
        worker_path=PREFIX + 'late/worker_module_loader.py',
        worker_bytes=16290, worker_blob='197586c3a4d47df287192f0ac0c7bd2ca5b0a4ba',
        source_bytes=495104),
    'N10-late-single-owner': dict(
        approval_git='824651e44e1d30840dcf0558b7e134f5ab7f5302',
        approval_path=PREFIX + 'late/approvals/N10-late-single-owner.json',
        approval_bytes=16169, approval_blob='7e248717924d1749e68b3f416e0040775bc92fdd',
        worker_git='4930c1cb485cd7a698043c581629aa39b7ff1edc',
        worker_path=PREFIX + 'late/worker_single_owner.py',
        worker_bytes=16345, worker_blob='5ff295f5002c89433eb5869daea81341eaa2a3c1',
        source_bytes=495159),
}
COMPILER_GIT = '5408a710bedab77964115d64e59d782ee22d65cc'
CONTRACT_GIT = '48600144e9b8a93262714b1bdd272506c50aeb72'


def require(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True,
                      allow_nan=False).encode('ascii')


def git(root, *args):
    require(len(args) == 2 and args[0] in ('show', 'rev-parse'), 'read-only Git recipe')
    result = subprocess.run(['git', *args], cwd=root, capture_output=True, timeout=60, check=True)
    require(result.stderr == b'', 'Git object read wrote diagnostics')
    return result.stdout


def _selected(variant):
    require(type(variant) is str and variant in VARIANTS, 'unknown fixed variant')
    return VARIANTS[variant], VARIANTS[variant]['approval_path']


def _read_approval(root, revision, path, size, expected_blob):
    raw = git(root, 'show', revision + ':' + path)
    require(type(raw) is bytes and len(raw) == size and blob(raw) == expected_blob,
            'fixed external approval object differs')
    return json.loads(raw), raw


def _validate_record(record, variant, baseline):
    selected, _ = _selected(variant)
    require(type(record) is dict and set(record) == set(baseline)
            and record['schema'] == 'vive-scoped-origin-external-approval/1'
            and record['profile_name'] == 'captured-scoped-origin-observation/1',
            'wrong external approval schema/profile')
    require(record['compiler_revision'] == COMPILER_GIT
            and record['contract_revision'] == CONTRACT_GIT
            and record['namespaces'] == ['surface', 'surface.tools']
            and record['entrypoint'] == 'surface.tools.worker', 'wrong external profile identity')
    require(type(record['member_count']) is int and record['member_count'] == 43
            and type(record['members']) is list and len(record['members']) == 43,
            'wrong external member count')
    rows, names = [], []
    for row in record['members']:
        require(type(row) is dict and set(row) ==
                {'module', 'physical', 'logical', 'package', 'git', 'blob', 'bytes'}
                and all(type(row[k]) is str and row[k] for k in
                        ('module', 'physical', 'logical', 'git', 'blob'))
                and type(row['package']) is bool and type(row['bytes']) is int
                and 0 < row['bytes'] <= 262144, 'invalid external member properties')
        logical = row['module'].replace('.', '/') + ('/__init__.py' if row['package'] else '.py')
        require(row['logical'] == logical and row['package'] is (row['module'] == 'surface.compiler'),
                'external logical package/path differs')
        names.append(row['module'])
        rows.append(dict(module=row['module'], path=row['logical'], package=row['package'], blob=row['blob']))
    require(len(set(names)) == 43 and names == sorted(names)
            and sum(name == 'surface.compiler' or name.startswith('surface.compiler.') for name in names) == 39,
            'duplicate/missing external member')
    expected_worker = dict(module='surface.tools.worker', physical=selected['worker_path'],
        logical='surface/tools/worker.py', package=False, git=selected['worker_git'],
        blob=selected['worker_blob'], bytes=selected['worker_bytes'])
    require(canonical(record['members'][-1]) == canonical(expected_worker), 'wrong fixed variant worker')
    require(canonical(record['members'][:-1]) == canonical(baseline['members'][:-1]),
            'changed42 baseline members')
    require(type(record['source_bytes']) is int
            and sum(row['bytes'] for row in record['members']) == record['source_bytes'] == selected['source_bytes'],
            'external captured byte inventory differs')
    require(canonical(record['bootstrap']) == canonical(baseline['bootstrap'])
            and canonical(record['query']) == canonical(baseline['query']), 'changed baseline bootstrap/query')
    return dict(schema='vive-captured-profile/1', namespaces=record['namespaces'],
                entrypoint=record['entrypoint'], members=rows)


def approved(root, variant):
    """Read the fixed external map before any source encoding or writes."""
    selected, path = _selected(variant)
    record, raw = _read_approval(root, selected['approval_git'], path,
                                 selected['approval_bytes'], selected['approval_blob'])
    baseline, _ = _read_approval(root, BASELINE['git'], BASELINE['path'], BASELINE['bytes'], BASELINE['blob'])
    profile = _validate_record(record, variant, baseline)
    for row in record['members']:
        actual = git(root, 'rev-parse', row['git'] + ':' + row['physical']).decode().strip()
        require(actual == row['blob'], 'external approval differs from addressed object')
    bootstrap = record['bootstrap']
    actual = git(root, 'rev-parse', bootstrap['git'] + ':' + bootstrap['path']).decode().strip()
    require(actual == bootstrap['blob'], 'external bootstrap differs from addressed object')
    return record, profile, raw


def verify_offered_profile(root, variant, offered):
    """Reject a complete offered map against only the fixed external authority."""
    _selected(variant)
    require(type(offered) is dict and set(offered) == {'schema', 'namespaces', 'entrypoint', 'members'},
            'external-member-approval')
    require(type(offered['schema']) is str and type(offered['entrypoint']) is str
            and type(offered['namespaces']) is list
            and all(type(name) is str for name in offered['namespaces'])
            and type(offered['members']) is list and len(offered['members']) == 43,
            'external-member-approval')
    for row in offered['members']:
        require(type(row) is dict and set(row) == {'module', 'path', 'package', 'blob'}
                and all(type(row[k]) is str for k in ('module', 'path', 'blob'))
                and type(row['package']) is bool, 'external-member-approval')
    _, expected, _ = approved(root, variant)
    require(canonical(offered) == canonical(expected), 'external-member-approval')


def capture(root, variant, output):
    """Prospective encoding only; source approval grants no authority to call it."""
    root, output = Path(root), Path(output)
    record, profile, approval_raw = approved(root, variant)
    verify_offered_profile(root, variant, profile)
    directory = output / 'installation'
    require(not directory.exists() and not directory.is_symlink(), 'use a fresh installation directory')
    sources = []
    for row in record['members']:
        raw = git(root, 'show', row['git'] + ':' + row['physical'])
        require(blob(raw) == row['blob'] and len(raw) == row['bytes'],
                'captured object differs from external approval')
        sources.append((row['module'], raw))
    bootstrap = record['bootstrap']
    bootstrap_raw = git(root, 'show', bootstrap['git'] + ':' + bootstrap['path'])
    require(blob(bootstrap_raw) == bootstrap['blob'] and len(bootstrap_raw) == bootstrap['bytes'] == 9766,
            'trusted bootstrap differs')
    bundle = dict(schema='vive-captured-bundle/1', members=[
        dict(module=name, source_b64=base64.b64encode(raw).decode('ascii')) for name, raw in sources])
    selected, path = _selected(variant)
    metadata = dict(profile_name=record['profile_name'], variant=variant, installation=blob(canonical(profile)),
        approval_git=selected['approval_git'], approval_path=path, approval_blob=blob(approval_raw),
        compiler_revision=record['compiler_revision'], bootstrap_blob=bootstrap['blob'],
        member_count=43, source_bytes=record['source_bytes'], members=record['members'])
    directory.mkdir(parents=True)
    for name, value in [('profile.json', profile), ('bundle.json', bundle), ('manifest.json', metadata)]:
        (directory / name).write_bytes(json.dumps(value, sort_keys=True, indent=2,
                ensure_ascii=False, allow_nan=False).encode() + b'\n')
    (directory / 'approval.json').write_bytes(approval_raw)
    (directory / 'captured_loader.py').write_bytes(bootstrap_raw)
    return directory, metadata
