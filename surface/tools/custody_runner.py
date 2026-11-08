# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Request-owned transport for one fixed captured custody installation.

Caller-owned runtime/host selection and final source/provider checks are separate.
The fixed bootstrap bounds emission; the transport has no hostile-stream memory
ceiling. This is neither a Python sandbox nor public custody/native authority.
"""
import base64
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path

from . import linux_processes
from .custody_selection import parse_selection
from .source_file import open_regular

MAX_REQUEST_BYTES = 256 * 1024
MAX_STDIN_BYTES = 2 * 1024 * 1024
MAX_WIRE_BYTES = 16 * 1024
_ENV = {'PATH': '/usr/sbin:/usr/bin:/bin', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC'}
_OBJECTS = (
    ('approval.json', 15882, 'b986224d996956bfdb54d78f4b0e4f695f54675c'),
    ('bundle.json', 662030, 'bb2a74514c0b8589287c3e671d4d4ad08ca659c5'),
    ('captured_loader.py', 9766, 'ba1ca5fe1d561ee85f720184e3cc8fb20169b805'),
    ('manifest.json', 14826, 'cfcb75876d0026b5a587f295f8b86e7cc2dae528'),
    ('profile.json', 8520, 'ea8967282c7550c9d400e1fa45568f83eb5c71a5'),
)

# Additional trusted launch source: no Surface import or mutable source pathname.
# All three payload objects are verified before any bootstrap code executes.
FIXED_LAUNCHER = r'''
import base64, hashlib, json, sys, types

def need(value):
    if not value:
        raise ValueError('launcher-input')

def pairs(rows):
    result = {}
    for key, value in rows:
        need(key not in result)
        result[key] = value
    return result

def number(_):
    raise ValueError('integer-json')

def integer_json(raw):
    value = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs,
                       parse_float=number, parse_constant=number)
    pending = [value]
    while pending:
        item = pending.pop()
        if type(item) is str:
            item.encode('utf-8')
        elif type(item) is dict:
            pending.extend(item); pending.extend(item.values())
        elif type(item) is list:
            pending.extend(item)
    return value

bootstrap = None
try:
    raw = sys.stdin.buffer.read(2097153)
    need(len(raw) <= 2097152)
    envelope = integer_json(raw)
    need(type(envelope) is dict and set(envelope) ==
         {'bootstrap_b64', 'profile_b64', 'bundle_b64', 'request'})
    objects = {}
    for key, size, digest in (
        ('bootstrap_b64', 9766, 'ba1ca5fe1d561ee85f720184e3cc8fb20169b805'),
        ('profile_b64', 8520, 'ea8967282c7550c9d400e1fa45568f83eb5c71a5'),
        ('bundle_b64', 662030, 'bb2a74514c0b8589287c3e671d4d4ad08ca659c5'),
    ):
        text = envelope[key]
        need(type(text) is str and len(text) <= 4*((size+2)//3))
        data = base64.b64decode(text, validate=True)
        need(len(data) == size and hashlib.sha1(
            b'blob '+str(len(data)).encode('ascii')+b'\0'+data).hexdigest() == digest)
        objects[key] = data
    request = envelope['request']
    need(type(request) is dict and set(request) ==
         {'schema', 'source', 'provider', 'artifact', 'build_record', 'selection'})
    request_raw = json.dumps(request, sort_keys=True, separators=(',', ':'),
                             ensure_ascii=False, allow_nan=False).encode('utf-8')
    need(len(request_raw) <= 262144)
    profile = integer_json(objects['profile_b64'])
    bundle = integer_json(objects['bundle_b64'])
    bootstrap = types.ModuleType('_vive_custody_bootstrap')
    bootstrap.__file__ = 'vive-captured-bootstrap://ba1ca5fe1d561ee85f720184e3cc8fb20169b805'
    exec(compile(objects['bootstrap_b64'], bootstrap.__file__, 'exec',
                 dont_inherit=True), bootstrap.__dict__)
    wire = bootstrap.run(profile, bundle, request)
except Exception as error:
    if bootstrap is not None and hasattr(bootstrap, 'Unavailable') and isinstance(error, bootstrap.Unavailable):
        wire = json.dumps(dict(status='unavailable', reason=error.reason)).encode('ascii')
    else:
        wire = b'{"status":"unavailable","reason":"worker-failed"}'
    status = 2
else:
    status = 0
sys.stdout.buffer.write(wire+b'\n')
raise SystemExit(status)
'''


class RunnerError(ValueError):
    pass


class OutputBudgetExceeded(RunnerError):
    """Complete raw result is retained; no trimming or success is implied."""
    def __init__(self, result):
        self.result = result
        self.stdout, self.stderr, self.returncode = result.stdout, result.stderr, result.returncode
        super().__init__('captured worker exceeded postcollection 16KiB wire budget')


def _need(value, reason):
    if not value:
        raise RunnerError(reason)


def _blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()


def _canonical(value):
    try:
        raw = json.dumps(value, sort_keys=True, separators=(',', ':'),
                         ensure_ascii=False, allow_nan=False).encode('utf-8')
        pending = [value]
        while pending:
            item = pending.pop()
            if type(item) is dict:
                _need(all(type(key) is str for key in item), 'integer JSON keys required')
                pending.extend(item.values())
            elif type(item) is list:
                pending.extend(item)
            else:
                _need(item is None or type(item) in (str, int, bool), 'integer JSON required')
        return raw
    except (TypeError, ValueError, UnicodeError, RecursionError) as error:
        raise RunnerError('integer JSON required') from error


def _request(request):
    raw = _canonical(request)
    _need(len(raw) <= MAX_REQUEST_BYTES, 'request exceeds 256KiB')
    owned = json.loads(raw)
    _need(type(owned) is dict and set(owned) ==
          {'schema', 'source', 'provider', 'artifact', 'build_record', 'selection'}
          and owned['schema'] == 'internal-captured-bridge-request/1', 'closed worker request required')
    for key in ('source', 'provider', 'artifact', 'build_record'):
        value = owned[key]
        _need(type(value) is str and bool(value) and '\0' not in value
              and Path(value).is_absolute(), 'absolute worker request paths required')
    owned['selection'] = parse_selection(_canonical(owned['selection'])).as_json()
    return owned, _canonical(owned)


def _identity(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode)


@dataclass(frozen=True)
class InputObject:
    path: str
    bytes: int
    blob: str
    identity: tuple


@dataclass(frozen=True)
class PreparedWorker:
    stdin: bytes
    request_bytes: bytes
    inputs: tuple[InputObject, ...]
    _owned: tuple | None = field(default=None, repr=False, compare=False)


def prepare_request(directory, request):
    """Own the fixed five images and complete request; grant no live authority."""
    owned, request_raw = _request(request)
    directory = Path(directory).absolute()
    _need(directory == directory.resolve(strict=True) and directory.is_dir(),
          'canonical installation directory required')
    images, roster = {}, []
    for name, size, digest in _OBJECTS:
        path = directory/name
        with open_regular(path) as (stream, before):
            _need(before.st_size == size, 'installation byte size differs: '+name)
            raw = stream.read(size+1)
            _need(_identity(before) == _identity(os.fstat(stream.fileno())) == _identity(path.lstat()),
                  'installation file changed during read: '+name)
        _need(len(raw) == size and _blob(raw) == digest, 'installation byte object differs: '+name)
        images[name] = raw
        roster.append(InputObject(str(path), size, digest, _identity(before)))
    envelope = dict(bootstrap_b64=base64.b64encode(images['captured_loader.py']).decode('ascii'),
        profile_b64=base64.b64encode(images['profile.json']).decode('ascii'),
        bundle_b64=base64.b64encode(images['bundle.json']).decode('ascii'), request=owned)
    stdin = _canonical(envelope)+b'\n'
    _need(len(stdin) <= MAX_STDIN_BYTES, 'launcher stdin exceeds 2MiB')
    inputs = tuple(roster)
    return PreparedWorker(stdin, request_raw, inputs, (stdin, request_raw, inputs))


def run_worker(prepared, *, interpreter, cwd, optimize=0):
    """Launch once with original binary streams; caller owns runtime approval.

    Linux WNOWAIT/default SIGCHLD/no external reaper assumptions belong to the
    selected caller/helper. This module never resets caller signal policy.
    Transport exceptions retain the helper's complete partial streams. Nonzero
    exits/stderr remain raw process results for later complete-frame admission.
    """
    _need(type(prepared) is PreparedWorker and type(prepared.stdin) is bytes
          and type(prepared.request_bytes) is bytes and type(prepared.inputs) is tuple
          and type(prepared._owned) is tuple and len(prepared._owned) == 3
          and type(prepared._owned[0]) is bytes and type(prepared._owned[1]) is bytes
          and type(prepared._owned[2]) is tuple
          and all(type(row) is InputObject and type(row.path) is str
                  and type(row.bytes) is int and type(row.blob) is str
                  and type(row.identity) is tuple and all(type(part) is int for part in row.identity)
                  for row in prepared.inputs)
          and (prepared.stdin, prepared.request_bytes, prepared.inputs) == prepared._owned
          and len(prepared.stdin) <= MAX_STDIN_BYTES
          and len(prepared.request_bytes) <= MAX_REQUEST_BYTES, 'owned prepared worker required')
    _need(type(optimize) is int and optimize in (0, 1), 'selected optimization mode required')
    interpreter, cwd = os.fspath(interpreter), os.fspath(cwd)
    _need(all(type(value) is str and bool(value) and '\0' not in value and Path(value).is_absolute()
              for value in (interpreter, cwd)), 'selected absolute interpreter/cwd required')
    argv = [interpreter, '-I', '-S', '-B', *(['-O'] if optimize else []), '-c', FIXED_LAUNCHER]
    result = linux_processes.run_process(argv, cwd=cwd, stdin=prepared.stdin,
        timeout=600, env=dict(_ENV), binary=True)
    if type(result.stdout) is bytes and len(result.stdout) > MAX_WIRE_BYTES:
        raise OutputBudgetExceeded(result)
    return result
