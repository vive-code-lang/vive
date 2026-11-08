# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""One fixed current-parser source map; encoding requires separate selection."""
import base64
import hashlib
import json
from pathlib import Path
import subprocess

PREFIX = 'surface/tests/context/scope-origins/captured/parser95df/'
FIXED_APPROVAL = dict(git='3137b7300f52f69458f502fbaa36168aa303bb16',
    path=PREFIX+'approval.json', bytes=15882,
    blob='b986224d996956bfdb54d78f4b0e4f695f54675c')
COMPILER = 'ba0f27482f8a913a232a682c556bafc95e1cc716'
CONTRACT = '881116bcc693c2e8849bd70fe0a9eee412d8a2c4'
BOOTSTRAP = dict(git='eff28c08313aff05e133bcaa17e673047f3c84f8',
    path='surface/tools/captured_loader.py', bytes=9766,
    blob='ba1ca5fe1d561ee85f720184e3cc8fb20169b805')
RECORD_KEYS = {'schema','profile_name','contract_revision','compiler_revision',
    'namespaces','entrypoint','members','member_count','source_bytes','bootstrap',
    'query','remaining_launch_gates','trust'}
MEMBER_KEYS = {'module','physical','logical','package','git','blob','bytes'}
FRAME_ERROR = 'closed ordered batch header/framing differs'
PAYLOAD_ERROR = 'exact batch payload bytes/hash/terminator differs'


def require(value, reason):
    if not value:
        raise ValueError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True, allow_nan=False).encode('ascii')


def same(actual, expected, reason):
    pending = [(actual, expected)]
    while pending:
        left, right = pending.pop()
        require(type(left) is type(right), reason)
        if type(right) is dict:
            require(set(left) == set(right), reason)
            pending.extend((left[key], value) for key, value in right.items())
        elif type(right) is list:
            require(len(left) == len(right), reason)
            pending.extend(zip(left, right))
        else:
            require(right is None or type(right) in (str, int, bool), reason)
            require(left == right, reason)


def git(root, *args, data=None):
    show = args == ('show', FIXED_APPROVAL['git']+':'+FIXED_APPROVAL['path'])
    batch = args in (('cat-file','--batch-check'), ('cat-file','--batch'))
    require((show and data is None) or (batch and type(data) is bytes),
            'fixed read-only Git command required')
    result = subprocess.run(['/usr/bin/git', *args], cwd=root, input=data,
                            capture_output=True, timeout=60)
    require(type(result.returncode) is int and result.returncode == 0
            and type(result.stderr) is bytes
            and result.stderr == b'', 'read-only Git process result differs')
    reason = ('fixed external approval object differs' if show else
              FRAME_ERROR if args[-1] == '--batch-check' else PAYLOAD_ERROR)
    require(type(result.stdout) is bytes, reason)
    return result.stdout


def _oid(value):
    return type(value) is str and len(value) == 40 and set(value) <= set('0123456789abcdef')


def _project(record):
    require(type(record) is dict and set(record) == RECORD_KEYS,
            'fixed external approval shape differs')
    require(record['schema'] == 'vive-scoped-origin-external-approval/1'
            and record['profile_name'] == 'captured-scoped-origin-observation/1'
            and record['compiler_revision'] == COMPILER
            and record['contract_revision'] == CONTRACT,
            'fixed external approval identity differs')
    same(record['namespaces'], ['surface','surface.tools'], 'fixed namespace selection')
    same(record['entrypoint'], 'surface.tools.worker', 'fixed entrypoint selection')
    require(type(record['member_count']) is int and record['member_count'] == 43
            and type(record['members']) is list and len(record['members']) == 43,
            'complete43 external members required')
    rows, names, total = [], [], 0
    for row in record['members']:
        require(type(row) is dict and set(row) == MEMBER_KEYS
                and all(type(row[key]) is str and row[key] for key in
                        ('module','physical','logical','git','blob'))
                and type(row['package']) is bool and type(row['bytes']) is int
                and 0 < row['bytes'] <= 262144 and _oid(row['git']) and _oid(row['blob']),
                'complete typed external member required')
        name = row['module']
        require(row['logical'] == name.replace('.', '/')+('/__init__.py' if row['package'] else '.py')
                and row['package'] is (name == 'surface.compiler'), 'external logical member differs')
        if name == 'surface.compiler' or name.startswith('surface.compiler.'):
            require(row['git'] == COMPILER and row['physical'] == row['logical'],
                    'fixed compiler address differs')
        names.append(name); total += row['bytes']
        rows.append(dict(module=name, path=row['logical'], package=row['package'], blob=row['blob']))
    require(names == sorted(names) and len(set(names)) == 43
            and sum(n == 'surface.compiler' or n.startswith('surface.compiler.') for n in names) == 39,
            'complete ordered compiler/tool closure required')
    require(type(record['source_bytes']) is int and record['source_bytes'] == total == 493674,
            'complete source byte inventory differs')
    same(record['bootstrap'], BOOTSTRAP, 'fixed bootstrap differs')
    return dict(schema='vive-captured-profile/1', namespaces=list(record['namespaces']),
                entrypoint=record['entrypoint'], members=rows)


def _objects(record):
    return [dict(oid=row['blob'], type='blob', bytes=row['bytes'])
            for row in [*record['members'], record['bootstrap']]]


def _requests(record):
    addresses = [row['git']+':'+row['physical'] for row in record['members']]
    addresses.append(record['bootstrap']['git']+':'+record['bootstrap']['path'])
    require(all('\n' not in value and '\0' not in value for value in addresses),
            'fixed batch addresses required')
    return ('\n'.join(addresses)+'\n').encode('utf-8')


def _headers(objects):
    require(type(objects) is list and 0 < len(objects) <= 64, FRAME_ERROR)
    result = []
    for row in objects:
        require(type(row) is dict and set(row) == {'oid','type','bytes'}
                and _oid(row['oid']) and row['type'] == 'blob'
                and type(row['bytes']) is int and 0 < row['bytes'] <= 262144, FRAME_ERROR)
        result.append((row['oid']+' blob '+str(row['bytes'])+'\n').encode('ascii'))
    require(sum(row['bytes'] for row in objects) <= 2*1024*1024, FRAME_ERROR)
    return result


def _batch_metadata(raw, objects):
    headers = _headers(objects)
    require(type(raw) is bytes and raw == b''.join(headers), FRAME_ERROR)
    return None


def _batch_payloads(raw, objects):
    headers = _headers(objects)
    require(type(raw) is bytes, PAYLOAD_ERROR)
    position, result = 0, []
    for row, header in zip(objects, headers):
        require(raw[position:position+len(header)] == header, PAYLOAD_ERROR)
        position += len(header)
        payload = raw[position:position+row['bytes']]
        require(len(payload) == row['bytes'] and blob(payload) == row['oid'], PAYLOAD_ERROR)
        position += row['bytes']
        require(raw[position:position+1] == b'\n', PAYLOAD_ERROR)
        position += 1; result.append(payload)
    require(position == len(raw), PAYLOAD_ERROR)
    return result


def approved(root):
    raw = git(root, 'show', FIXED_APPROVAL['git']+':'+FIXED_APPROVAL['path'])
    require(type(raw) is bytes and len(raw) == FIXED_APPROVAL['bytes']
            and blob(raw) == FIXED_APPROVAL['blob'], 'fixed external approval object differs')
    record = json.loads(raw)
    profile = _project(record)
    _batch_metadata(git(root, 'cat-file', '--batch-check', data=_requests(record)), _objects(record))
    return record, profile, raw


def verify_offered_profile(root, offered):
    _, expected, _ = approved(root)
    same(offered, expected, 'external-member-approval')


def capture(root, output):
    """Prospective data encoding; source approval alone never authorizes a call."""
    record, profile, approval_raw = approved(root)
    sources = _batch_payloads(git(root, 'cat-file', '--batch', data=_requests(record)), _objects(record))
    # Every object and the empty tail validated before encoding or any write.
    directory = Path(output) / 'installation'
    require(not directory.exists() and not directory.is_symlink(), 'fresh installation directory required')
    bundle = dict(schema='vive-captured-bundle/1', members=[
        dict(module=row['module'], source_b64=base64.b64encode(raw).decode('ascii'))
        for row, raw in zip(record['members'], sources[:-1])])
    metadata = dict(profile_name=record['profile_name'], installation=blob(canonical(profile)),
        approval_git=FIXED_APPROVAL['git'], approval_path=FIXED_APPROVAL['path'],
        approval_blob=blob(approval_raw), compiler_revision=record['compiler_revision'],
        bootstrap_blob=record['bootstrap']['blob'], member_count=43,
        source_bytes=record['source_bytes'], members=record['members'])
    directory.mkdir(mode=0o700, parents=True)
    for name, value in [('profile.json',profile),('bundle.json',bundle),('manifest.json',metadata)]:
        (directory/name).write_bytes(json.dumps(value, sort_keys=True, indent=2,
            ensure_ascii=False, allow_nan=False).encode('utf-8')+b'\n')
    (directory/'approval.json').write_bytes(approval_raw)
    (directory/'captured_loader.py').write_bytes(sources[-1])
    return directory, metadata
