"""Closed smoke selections and Linux ownership/data utilities; no import effects."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile
import time
import types

ROOT_EXECUTION_SELECTION = (
    'b381ba708ed3d0494ff47232036fd540d6dae0a5',
    '34fbbba4abd7faf4421b24375d519d9340c56cf9',
)  # Root-reviewed exact interpreter/helper/packet selection; no fallback.
SELECTION_PATH = 'surface/tests/cross_layer/process-smoke/execution-selection.json'
PACKET_GIT = '91bde93998fc8b5bbcb17e723060c0e15524bd03'
PACKET_PATH = 'surface/tests/cross_layer/process-smoke'
HELPER_GIT = 'fb8bf7aebac174bc1d93c6fa748238e9a820ce58'
HELPER_PATH = 'surface/tests/cross_layer/linux_processes.py'
HELPER_BLOB = 'ac4b2db41d7bb290bc9c78144357560458f64e59'
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', LANG='C.UTF-8',
           TZ='UTC', PYTHONDONTWRITEBYTECODE='1')


def need(test, message):
    if not test:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def decode(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _: need(False, 'nonfinite JSON'))


def same(actual, expected):
    if type(actual) is not type(expected):
        return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(same(actual[k], v) for k, v in expected.items())
    if type(expected) is list:
        return len(actual) == len(expected) and all(same(a, b) for a, b in zip(actual, expected))
    return actual == expected


def identity(info):
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode]


def raw_file(path):
    need(path.is_absolute() and path.resolve(strict=True) == path and not path.is_symlink(), 'noncanonical input')
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK | os.O_NOFOLLOW), 'rb') as stream:
        before = os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode), 'nonregular input')
        raw = stream.read()
        need(identity(before) == identity(os.fstat(stream.fileno())) == identity(path.lstat()), 'input changed')
    return raw


def fact(path):
    raw = raw_file(path)
    return dict(path=str(path), bytes=len(raw), blob=blob(raw), identity=identity(path.stat()))


def save(path, value):
    raw = (json.dumps(value, indent=2, allow_nan=False) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix='.record-', delete=False) as stream:
        stage = Path(stream.name)
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    need(raw_file(stage) == raw, 'record readback mismatch')
    os.replace(stage, path)


def load_code(path, name, expected=None):
    raw = raw_file(path)
    need(expected is None or blob(raw) == expected, 'loaded source differs from exact selection')
    module = types.ModuleType(name)
    module.__file__ = str(path)
    exec(compile(raw, str(path), 'exec'), module.__dict__)
    return module


def initialize_linux():
    need(sys.platform == 'linux' and os.uname().machine == 'x86_64', 'Linux x86_64 host required')
    need(ctypes.sizeof(ctypes.c_int) == 4 and ctypes.sizeof(ctypes.c_ulong) == ctypes.sizeof(ctypes.c_void_p) == 8,
         'reviewed LP64 ctypes word/pointer ABI required')
    need(callable(getattr(os, 'waitid', None)) and hasattr(os, 'WNOWAIT'), 'WNOWAIT required')
    # This selected CPython reset is relied on to replace SA_NOCLDWAIT flags;
    # getsignal alone is not an action-flags probe. No child/thread exists yet.
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    libc = ctypes.CDLL(None, use_errno=True)
    prctl = libc.prctl
    prctl.argtypes, prctl.restype = [ctypes.c_int], ctypes.c_int
    # prctl is variadic: first option is int, remaining words/pointer explicit.
    need(prctl(36, ctypes.c_ulong(1), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)) == 0,
         'PR_SET_CHILD_SUBREAPER failed')
    current = ctypes.c_int(-1)
    need(prctl(37, ctypes.byref(current), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0)) == 0
         and current.value == 1, 'PR_GET_CHILD_SUBREAPER failed')
    return dict(SIGCHLD='explicit SIG_DFL reset', SA_NOCLDWAIT='trusted reviewed CPython/libc/Linux reset, not ABI-inspected',
                subreaper=True, prctl_options=[36, 37], ABI='Linux x86_64 LP64; int32 option + explicit unsigned-long/pointer varargs')


class Inputs:
    def __init__(self, root, revision):
        need(ROOT_EXECUTION_SELECTION is not None, 'Root execution selection not supplied; no initialization/launch allowed')
        self.root, self.revision, self.records, self.git_commands = root, revision, {}, []
        raw = raw_file(root / SELECTION_PATH)
        need(blob(raw) == ROOT_EXECUTION_SELECTION[1], 'unknown Root execution selection')
        self.selection = decode(raw)
        need(set(self.selection) == {'schema', 'helper_git', 'helper_blob', 'packet_git', 'environment', 'interpreter'}
             and self.selection['schema'] == 'linux-process-smoke-external-execution/1'
             and self.selection['helper_git'] == HELPER_GIT and self.selection['helper_blob'] == HELPER_BLOB
             and self.selection['packet_git'] == PACKET_GIT and same(self.selection['environment'], ENV), 'unknown execution profile')
        python = self.selection['interpreter']
        logical = Path(python['logical'])
        need(str(Path(sys.executable).absolute()) == str(logical) and str(logical.resolve(strict=True)) == python['canonical'],
             'unknown interpreter association')
        need(fact(Path(python['canonical'])) == python['file'] and identity(logical.lstat()) == python['logical_identity'],
             'unknown interpreter bytes/identity')
        need(list(sys.version_info[:3]) == [3, 12, 7] and sys.implementation.name == 'cpython'
             and sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode and not sys.flags.optimize,
             'selected normal-I-B-S CPython3.12.7 required')
        self.initialization = initialize_linux()
        need(self.git('show', ROOT_EXECUTION_SELECTION[0] + ':' + SELECTION_PATH).encode() + b'\n' == raw,
             'Root selection differs from addressed Git bytes')
        self.git_guard()
        for line in self.git('ls-tree', '-r', PACKET_GIT, '--', PACKET_PATH).splitlines():
            meta, relative = line.split('\t'); mode, kind, obj = meta.split()
            need(kind == 'blob' and mode == '100644', 'unknown packet node')
            self.keep(root / relative, obj)
        self.keep(root / HELPER_PATH, HELPER_BLOB)
        self.keep(root / SELECTION_PATH, ROOT_EXECUTION_SELECTION[1])
        self.keep(Path(python['canonical']))
        self.packet = root / PACKET_PATH
        self.cases = decode(raw_file(self.packet / 'CASES.json'))

    def git(self, *args):
        done = subprocess.run(['/usr/bin/git', *args], cwd=self.root, env=ENV, capture_output=True, check=False)
        self.git_commands.append(dict(argv=['/usr/bin/git', *args], returncode=done.returncode,
                                      stdout=done.stdout.decode(), stderr=done.stderr.decode()))
        need(done.returncode == 0, 'provenance Git command failed')
        return done.stdout.decode().rstrip('\n')

    def git_guard(self):
        need(self.git('rev-parse', 'HEAD') == self.revision and self.git('status', '--porcelain', '--untracked-files=all') == '',
             'Root-selected actual producing HEAD/source not clean')

    def keep(self, path, expected=None):
        value = fact(path)
        need(expected is None or value['blob'] == expected, 'selected input blob mismatch')
        need(path not in self.records or self.records[path] == value, 'protected input changed')
        self.records[path] = value
        return value

    def guard(self):
        self.git_guard()
        for path, value in self.records.items():
            need(fact(path) == value, 'selected/owned input changed')
        python = self.selection['interpreter']
        need(str(Path(python['logical']).resolve(strict=True)) == python['canonical']
             and identity(Path(python['logical']).lstat()) == python['logical_identity'], 'interpreter link changed')


def check_stream(actual, expected):
    value = bytes.fromhex(expected['hex']) if expected['type'] == 'bytes' else expected['value']
    need(same(actual, value), 'complete typed stream mismatch')


def observe_result(case, result, error, leader_returncode):
    expected = case['expected']
    if expected['kind'] == 'CompletedProcess':
        need(error is None and result is not None and type(result.returncode) is int
             and result.returncode == expected['returncode'], 'wrong completed status')
        stdout, stderr = result.stdout, result.stderr
    else:
        required = subprocess.TimeoutExpired if expected['kind'] == 'TimeoutExpired' else KeyboardInterrupt
        need(type(error) is required and result is None, 'wrong timeout/interrupt cause')
        stdout, stderr = error.stdout, error.stderr
        need(not getattr(error, 'process_cleanup_errors', None), 'helper cleanup failure')
        if required is subprocess.TimeoutExpired:
            need(same(error.timeout, case['timeout_seconds']), 'wrong helper timeout')
    check_stream(stdout, expected['stdout']); check_stream(stderr, expected['stderr'])
    need(type(leader_returncode) is int and leader_returncode == case.get('owned_leader_returncode', expected.get('returncode')),
         'wrong actual owned leader status')
    return stdout, stderr
