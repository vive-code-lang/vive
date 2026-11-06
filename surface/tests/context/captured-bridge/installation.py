"""Source-pinned capture data; never import a checkout compiler or derive approval from a bundle."""
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = 'surface/tests/context/captured-bridge/'
COMPILER = '80f26bfb8033e367f12ff4247b03d3bd09d3458b'
FREEZE = 'aee3e3790d26a8841af0f2dcc642bf3a7185057e'
EXTRA = [('surface.tools.sealed_query', 'surface/tools/sealed_query.py'),
         ('surface.tools.checked_snapshot', 'surface/tools/checked_snapshot.py'),
         ('surface.tools.worker', HERE + 'worker.py'),
         ('surface.tools.profile_data', HERE + 'profile_data.py')]


def require(value, message):
    if not value: raise RuntimeError(message)


def git(root, *args):
    result = subprocess.run(['git', *args], cwd=root, capture_output=True, check=True)
    require(not result.stderr, 'Git source read wrote stderr'); return result.stdout


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')


def write(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False).encode('utf-8') + b'\n')


def capture(root, revision, output):
    require(re.fullmatch('[0-9a-f]{40}', revision) is not None, 'use full producing Source revision')
    directory = output / 'installation'; directory.mkdir()
    inventory_path = 'surface/tests/context/captured-compiler/compiler-inventory.json'
    raw_inventory = git(root, 'show', revision + ':' + inventory_path)
    inventory = json.loads(raw_inventory); require(len(inventory['members']) == 34, 'wrong compiler inventory')
    declarations = [(row['module'], row['path'], row['path'], row['package'], COMPILER)
                    for row in inventory['members']]
    declarations += [(name, physical, name.replace('.', '/') + '.py', False, revision) for name, physical in EXTRA]
    # Approved rows come from independently addressed Git objects, not source_b64.
    profile = dict(schema='vive-captured-profile/1', namespaces=['surface', 'surface.tools'],
                   entrypoint='surface.tools.worker', members=[])
    manifest = []
    for name, physical, logical, package, pin in declarations:
        approved = git(root, 'rev-parse', pin + ':' + physical).decode().strip()
        profile['members'].append(dict(module=name, path=logical, package=package, blob=approved))
        manifest.append(dict(module=name, physical=physical, logical=logical, git=pin, blob=approved))
    bundle = dict(schema='vive-captured-bundle/1', members=[])
    for row in manifest:
        raw = git(root, 'show', row['git'] + ':' + row['physical'])
        require(blob(raw) == row['blob'], 'Git capture differs from approved object')
        bundle['members'].append(dict(module=row['module'], source_b64=base64.b64encode(raw).decode('ascii')))
    require(len(profile['members']) == len(bundle['members']) == 38, 'wrong bridge member count')
    bootstrap = git(root, 'show', revision + ':surface/tools/captured_loader.py')
    (directory / 'captured_loader.py').write_bytes(bootstrap)
    (directory / 'compiler-inventory.json').write_bytes(raw_inventory)
    write(directory / 'profile.json', profile); write(directory / 'bundle.json', bundle)
    metadata = dict(installation=blob(canonical(profile)), producing_revision=revision,
                    bootstrap_blob=blob(bootstrap), members=manifest)
    write(directory / 'manifest.json', metadata)
    return directory, metadata
