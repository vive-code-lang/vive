"""Construct the refreshed research installation from external frozen approval.

No offered profile/bundle or request can choose its own approval record. This
producer imports no checkout compiler and executes no captured member.
"""
import base64
import hashlib
import json
from pathlib import Path
import subprocess

APPROVAL_GIT = '63601a853ed65ed45521d780369a0ae8f788be77'
APPROVAL_PATH = 'surface/tests/context/installed-refresh/approval.json'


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
    """Return a fresh approval/profile from independently addressed Git data."""
    raw = git(root, 'show', APPROVAL_GIT + ':' + APPROVAL_PATH)
    record = json.loads(raw)
    require(record['schema'] == 'vive-installed-refresh-external-approval/1' and
            record['profile_name'] == 'captured-source-provider-bridge-regular-io-r3/1', 'wrong external approval schema/profile')
    require(type(record['member_count']) is int and record['member_count'] == 38 and
            len(record['members']) == 38, 'wrong external member count')
    names = [row['module'] for row in record['members']]
    require(len(set(names)) == 38 and record['entrypoint'] in names, 'duplicate/missing external member')
    rows = []
    for row in record['members']:
        require(type(row['package']) is bool and type(row['bytes']) is int and row['bytes'] > 0,
                'invalid external member properties')
        logical = row['module'].replace('.', '/') + ('/__init__.py' if row['package'] else '.py')
        require(row['logical'] == logical and row['package'] is (row['module'] == 'surface.compiler'),
                'external logical package/path differs')
        actual = git(root, 'rev-parse', row['git'] + ':' + row['physical']).decode().strip()
        require(actual == row['blob'], 'external approval differs from addressed object')
        rows.append(dict(module=row['module'], path=row['logical'], package=row['package'], blob=row['blob']))
    profile = dict(schema='vive-captured-profile/1', namespaces=record['namespaces'],
                   entrypoint=record['entrypoint'], members=rows)
    return record, profile, raw


def verify_offered_profile(root, offered):
    """Consistency with a bundle is insufficient; compare external authority."""
    require(type(offered) is dict and set(offered) == {'schema', 'namespaces', 'entrypoint', 'members'},
            'external-member-approval')
    require(type(offered['schema']) is str and type(offered['entrypoint']) is str and
            type(offered['namespaces']) is list and
            all(type(name) is str for name in offered['namespaces']) and
            type(offered['members']) is list and len(offered['members']) == 38,
            'external-member-approval')
    for row in offered['members']:
        require(type(row) is dict and set(row) == {'module', 'path', 'package', 'blob'} and
                all(type(row[key]) is str for key in ('module', 'path', 'blob')) and
                type(row['package']) is bool, 'external-member-approval')
    _, expected, _ = approved(root)
    require(canonical(offered) == canonical(expected), 'external-member-approval')


def capture(root, output):
    """Build only the production-approved profile; faults use separate recipes."""
    root, output = Path(root), Path(output)
    directory = output / 'installation'
    require(not directory.exists(), 'use a fresh installation directory')
    record, profile, approval_raw = approved(root)
    # This explicit external comparison precedes encoding any offered sources.
    verify_offered_profile(root, profile)
    bundle = dict(schema='vive-captured-bundle/1', members=[])
    for row in record['members']:
        raw = git(root, 'show', row['git'] + ':' + row['physical'])
        require(blob(raw) == row['blob'] and len(raw) == row['bytes'], 'captured object differs from external approval')
        bundle['members'].append(dict(module=row['module'], source_b64=base64.b64encode(raw).decode('ascii')))
    require(sum(row['bytes'] for row in record['members']) == record['source_bytes'] == 369899,
            'external captured byte inventory differs')
    bootstrap = record['bootstrap']
    bootstrap_raw = git(root, 'show', bootstrap['git'] + ':' + bootstrap['path'])
    require(blob(bootstrap_raw) == bootstrap['blob'] and len(bootstrap_raw) == bootstrap['bytes'] == 9766,
            'trusted bootstrap differs')
    directory.mkdir(parents=True)
    metadata = dict(profile_name=record['profile_name'], installation=blob(canonical(profile)),
                    approval_git=APPROVAL_GIT, approval_path=APPROVAL_PATH, approval_blob=blob(approval_raw),
                    compiler_revision=record['compiler_revision'], bootstrap_blob=bootstrap['blob'],
                    member_count=38, source_bytes=record['source_bytes'], members=record['members'])
    for name, value in [('profile.json', profile), ('bundle.json', bundle), ('manifest.json', metadata)]:
        (directory / name).write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode() + b'\n')
    (directory / 'approval.json').write_bytes(approval_raw)
    (directory / 'captured_loader.py').write_bytes(bootstrap_raw)
    return directory, metadata
