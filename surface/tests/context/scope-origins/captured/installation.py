"""Draft scoped-origin installation recipe from fixed external source approval.

This source approval authorizes no encoding or launch yet. Root must approve the
recipe, receiver and runtime separately. No offered profile/bundle or request can
select this record, and no captured worker or policy approves its own source hash.
The recipe imports no language module and executes no captured member.
"""
import base64
import hashlib
import json
from pathlib import Path
import subprocess

APPROVAL_GIT = '29ceb84e8f7352fdcfb1dfd5069b660d1dec589c'
APPROVAL_PATH = 'surface/tests/context/scope-origins/captured/approval.json'


def require(value, message):
    if not value:
        raise ValueError(message)


def git(root, *args):
    result = subprocess.run(['git', *args], cwd=root, capture_output=True, timeout=60, check=True)
    require(not result.stderr, 'Git object read wrote diagnostics')
    return result.stdout


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')


def approved(root):
    """Return fresh data from the fixed external record, before source encoding."""
    raw = git(root, 'show', APPROVAL_GIT + ':' + APPROVAL_PATH)
    record = json.loads(raw)
    require(type(record) is dict and record.get('schema') == 'vive-scoped-origin-external-approval/1'
            and record.get('profile_name') == 'captured-scoped-origin-observation/1',
            'wrong external approval schema/profile')
    require(type(record['member_count']) is int and record['member_count'] == 43
            and type(record['members']) is list and len(record['members']) == 43,
            'wrong external member count')
    require(record['compiler_revision'] == '5408a710bedab77964115d64e59d782ee22d65cc'
            and record['contract_revision'] == 'ae2c10212e54e4776c8a595ba3ccc82ef36dd20d'
            and record['namespaces'] == ['surface', 'surface.tools']
            and record['entrypoint'] == 'surface.tools.worker', 'wrong external profile identity')
    names, rows = [], []
    for row in record['members']:
        require(type(row) is dict and set(row) ==
                {'module', 'physical', 'logical', 'package', 'git', 'blob', 'bytes'}
                and all(type(row[key]) is str and row[key] for key in
                        ('module', 'physical', 'logical', 'git', 'blob'))
                and type(row['package']) is bool and type(row['bytes']) is int
                and 0 < row['bytes'] <= 262144, 'invalid external member properties')
        logical = row['module'].replace('.', '/') + ('/__init__.py' if row['package'] else '.py')
        require(row['logical'] == logical and row['package'] is (row['module'] == 'surface.compiler'),
                'external logical package/path differs')
        actual = git(root, 'rev-parse', row['git'] + ':' + row['physical']).decode().strip()
        require(actual == row['blob'], 'external approval differs from addressed object')
        names.append(row['module'])
        rows.append(dict(module=row['module'], path=row['logical'], package=row['package'], blob=row['blob']))
    require(len(set(names)) == 43 and names == sorted(names)
            and record['entrypoint'] in names and 'surface.tools.profile_data' in names,
            'duplicate/missing external member')
    require(type(record['source_bytes']) is int
            and sum(row['bytes'] for row in record['members']) == record['source_bytes'] == 493257,
            'external captured byte inventory differs')
    bootstrap = record['bootstrap']
    require(bootstrap == dict(git='eff28c08313aff05e133bcaa17e673047f3c84f8',
                             path='surface/tools/captured_loader.py',
                             blob='ba1ca5fe1d561ee85f720184e3cc8fb20169b805', bytes=9766)
            and type(bootstrap['bytes']) is int, 'wrong external bootstrap')
    profile = dict(schema='vive-captured-profile/1', namespaces=record['namespaces'],
                   entrypoint=record['entrypoint'], members=rows)
    return record, profile, raw


def verify_offered_profile(root, offered):
    """The data-validation boundary: compare external authority without encoding."""
    require(type(offered) is dict and set(offered) == {'schema', 'namespaces', 'entrypoint', 'members'},
            'external-member-approval')
    require(type(offered['schema']) is str and type(offered['entrypoint']) is str
            and type(offered['namespaces']) is list
            and all(type(name) is str for name in offered['namespaces'])
            and type(offered['members']) is list and len(offered['members']) == 43,
            'external-member-approval')
    for row in offered['members']:
        require(type(row) is dict and set(row) == {'module', 'path', 'package', 'blob'}
                and all(type(row[key]) is str for key in ('module', 'path', 'blob'))
                and type(row['package']) is bool, 'external-member-approval')
    _, expected, _ = approved(root)
    require(canonical(offered) == canonical(expected), 'external-member-approval')


def capture(root, output):
    """Future encoding path; source approval alone does not authorize calling it."""
    root, output = Path(root), Path(output)
    directory = output / 'installation'
    require(not directory.exists(), 'use a fresh installation directory')
    record, profile, approval_raw = approved(root)
    # Complete external-map comparison precedes all source encoding and writes.
    verify_offered_profile(root, profile)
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
    directory.mkdir(parents=True)
    metadata = dict(profile_name=record['profile_name'], installation=blob(canonical(profile)),
                    approval_git=APPROVAL_GIT, approval_path=APPROVAL_PATH, approval_blob=blob(approval_raw),
                    compiler_revision=record['compiler_revision'], bootstrap_blob=bootstrap['blob'],
                    member_count=43, source_bytes=record['source_bytes'], members=record['members'])
    for name, value in [('profile.json', profile), ('bundle.json', bundle), ('manifest.json', metadata)]:
        (directory / name).write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode() + b'\n')
    (directory / 'approval.json').write_bytes(approval_raw)
    (directory / 'captured_loader.py').write_bytes(bootstrap_raw)
    return directory, metadata
