"""Internal Linux query execution from approved, sealed ELF bytes.

This authenticates selected bytes, not native correctness or source equivalence.
The Python/bootstrap, kernel and dynamic runtime remain trusted. No Lake build,
mutable-path execution, public facts basis or checked-context integration here.
"""
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import selectors
import signal
import stat
import subprocess
import sys
import time

MAX_ARTIFACT = 64 * 1024 * 1024
MAX_RECORD = 1024 * 1024
MAX_STDOUT = 32 * 1024 * 1024
MAX_STDERR = 64 * 1024
MAX_SECONDS = 120
_BLOB = re.compile(r'[0-9a-f]{40}\Z')
if sys.platform == 'linux':
    _SEALS = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL
_ENV = {'LC_ALL': 'C', 'TZ': 'UTC'}
# This reviewed child bootstrap is part of the captured executor source. Each request's
# creating thread lives through the query. An ordinary memfd exec preserves PDEATHSIG.
_EXEC = """\
import ctypes, os, signal, sys
prctl = ctypes.CDLL(None, use_errno=True).prctl
prctl.argtypes = (ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_ulong)
if prctl(1, signal.SIGKILL, 0, 0, 0) == -1:
    err = ctypes.get_errno()
    raise OSError(err, os.strerror(err))
if os.getppid() != int(sys.argv[1]):
    os.write(2, b'query: parent changed\\n')
    sys.exit(75)
os.execve(int(sys.argv[2]), ['declarations', '--snapshot', sys.argv[3]], {'LC_ALL':'C', 'TZ':'UTC'})
"""


class QueryUnavailable(RuntimeError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


class ProviderRejected(RuntimeError):
    """The actual selected query returned its dependency-rejection exit 65."""
    def __init__(self, stdout, stderr):
        self.stdout, self.stderr = stdout, stderr
        super().__init__('provider-rejected')


def _fail(reason):
    raise QueryUnavailable(reason)


def _blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()


def _pairs(rows):
    result = {}
    for name, value in rows:
        if name in result:
            _fail('query-json')
        result[name] = value
    return result


def _float(text):
    number = float(text)
    if not math.isfinite(number):
        _fail('query-json')
    return number


def _json(raw):
    try:
        return json.loads(raw.decode('utf-8'), object_pairs_hook=_pairs,
                          parse_float=_float, parse_constant=lambda _: _fail('query-json'))
    except (UnicodeError, ValueError, RecursionError) as error:
        raise QueryUnavailable('query-json') from error


def _bounded(value, ceiling):
    if type(value) is not int or not 0 <= value <= ceiling:
        _fail('query-limits')


class SealedQuery:
    @classmethod
    def capture(cls, path, *, expected_blob, expected_bytes, build_record,
                expected_record_blob):
        """Approval and its build record are explicitly trusted caller inputs.

        The record's artifact fields must match; this does not verify its owner
        assertion or freshly check the historical source inventory.
        """
        if sys.platform != 'linux' or not hasattr(os, 'memfd_create') or os.execve not in os.supports_fd:
            _fail('query-platform')
        if (not isinstance(expected_blob, str) or not _BLOB.fullmatch(expected_blob)
                or not isinstance(expected_record_blob, str) or not _BLOB.fullmatch(expected_record_blob)
                or type(expected_bytes) is not int or not 4 <= expected_bytes <= MAX_ARTIFACT
                or type(build_record) is not bytes or len(build_record) > MAX_RECORD):
            _fail('query-approval')
        if _blob(build_record) != expected_record_blob:
            _fail('query-approval')
        record = _json(build_record)
        artifact = record.get('query_artifact') if type(record) is dict else None
        if (type(artifact) is not dict or artifact.get('blob') != expected_blob
                or type(artifact.get('bytes')) is not int or artifact['bytes'] != expected_bytes):
            _fail('query-approval')
        writable = readonly = None
        try:
            writable = os.memfd_create('vive-declaration-query', os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
            total = 0
            source_fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK)
            with os.fdopen(source_fd, 'rb') as source:
                if not stat.S_ISREG(os.fstat(source.fileno()).st_mode):
                    _fail('query-artifact-kind')
                if os.fstat(source.fileno()).st_size > MAX_ARTIFACT:
                    _fail('query-artifact-budget')
                while chunk := source.read(min(1024 * 1024, expected_bytes - total + 1)):
                    total += len(chunk)
                    if total > expected_bytes:
                        _fail('query-artifact-mismatch')
                    view = memoryview(chunk)
                    while view:
                        written = os.write(writable, view)
                        if written <= 0:
                            _fail('query-capture')
                        view = view[written:]
            if total != expected_bytes:
                _fail('query-artifact-mismatch')
            fcntl.fcntl(writable, fcntl.F_ADD_SEALS, _SEALS)
            # This proc path opens only our sealed inode; it never executes or
            # reopens the mutable input pathname. Drop the writable view.
            readonly = os.open('/proc/self/fd/' + str(writable), os.O_RDONLY | os.O_CLOEXEC)
            a, b = os.fstat(writable), os.fstat(readonly)
            if (a.st_dev, a.st_ino, a.st_size) != (b.st_dev, b.st_ino, b.st_size):
                _fail('query-handle')
            os.close(writable); writable = None
            if fcntl.fcntl(readonly, fcntl.F_GET_SEALS) & _SEALS != _SEALS:
                _fail('query-seals')
            digest = hashlib.sha1(b'blob ' + str(total).encode('ascii') + b'\0')
            offset = 0
            while chunk := os.pread(readonly, 1024 * 1024, offset):
                digest.update(chunk); offset += len(chunk)
            if offset != total or digest.hexdigest() != expected_blob:
                _fail('query-artifact-mismatch')
            if os.pread(readonly, 4, 0) != b'\x7fELF':
                _fail('query-elf')
            result = cls(readonly, (b.st_dev, b.st_ino, b.st_size), expected_blob,
                         expected_record_blob)
            readonly = None
            return result
        except OSError as error:
            raise QueryUnavailable('query-capture') from error
        finally:
            if writable is not None:
                os.close(writable)
            if readonly is not None:
                os.close(readonly)

    def __init__(self, fd, inode, artifact_blob, record_blob):
        self._fd, self._inode = fd, inode
        self.artifact_blob, self.record_blob = artifact_blob, record_blob
        self._closed, self._failed, self._calls, self._configuration = False, False, 0, None

    def close(self):
        if not self._closed:
            self._closed = True
            fd, self._fd = self._fd, -1
            try:
                current = os.fstat(fd)
            except OSError:
                return  # a prior external close cannot grant another session
            if (current.st_dev, current.st_ino, current.st_size) == self._inode:
                os.close(fd)
            # A fault-injected reused descriptor belongs to its new owner.

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def snapshot(self, provider, *, cwd, stdout_limit=MAX_STDOUT,
                 stderr_limit=MAX_STDERR, seconds=MAX_SECONDS):
        """Return unvalidated JSON; caller must decode/compare full snapshots.

        Two calls maximum on one request-scoped handle. Any failed call poisons
        that session. This alone publishes no Source facts or provider freshness.
        """
        if self._closed or self._failed or self._calls >= 2:
            _fail('query-session')
        self._calls += 1
        try:
            _bounded(stdout_limit, MAX_STDOUT); _bounded(stderr_limit, MAX_STDERR)
            if type(seconds) not in (int, float) or not 0 < seconds <= MAX_SECONDS:
                _fail('query-limits')
            cwd = Path(cwd).resolve(strict=True)
            if not cwd.is_dir():
                _fail('query-config')
            requested = str(Path(provider).absolute())
            config = (requested, str(cwd), stdout_limit, stderr_limit, seconds)
            if self._configuration is not None and config != self._configuration:
                _fail('query-config')
            self._configuration = config
            current = os.fstat(self._fd)
            if ((current.st_dev, current.st_ino, current.st_size) != self._inode
                    or fcntl.fcntl(self._fd, fcntl.F_GET_SEALS) & _SEALS != _SEALS):
                _fail('query-handle')
            stdout, stderr, status = self._execute(requested, cwd, stdout_limit, stderr_limit, seconds)
            if status == 65:
                raise ProviderRejected(stdout, stderr)
            if status:
                _fail('query-exit')
            return _json(stdout)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            self._failed = True
            raise QueryUnavailable('query-execution') from error
        except BaseException:
            self._failed = True
            raise

    def _execute(self, requested, cwd, stdout_limit, stderr_limit, seconds):
        arguments = [sys.executable, '-I', '-S', '-B', '-c', _EXEC, str(os.getpid()), str(self._fd), requested]
        limits = dict(stdout=stdout_limit, stderr=stderr_limit)
        buffers = dict(stdout=bytearray(), stderr=bytearray())
        deadline = time.monotonic() + seconds
        with subprocess.Popen(arguments, cwd=cwd, env=dict(_ENV), stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              pass_fds=(self._fd,), start_new_session=True) as process:
            try:
                with selectors.DefaultSelector() as selector:
                    selector.register(process.stdout, selectors.EVENT_READ, 'stdout')
                    selector.register(process.stderr, selectors.EVENT_READ, 'stderr')
                    while selector.get_map():
                        remaining = deadline - time.monotonic()
                        if remaining <= 0:
                            _fail('query-timeout')
                        for key, _ in selector.select(remaining):
                            name = key.data
                            chunk = os.read(key.fd, min(65536, limits[name] - len(buffers[name]) + 1))
                            if not chunk:
                                selector.unregister(key.fileobj)
                                continue
                            buffers[name].extend(chunk)
                            if len(buffers[name]) > limits[name]:
                                _fail('query-' + name + '-budget')
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        _fail('query-timeout')
                    try:
                        status = process.wait(timeout=remaining)
                    except subprocess.TimeoutExpired:
                        _fail('query-timeout')
                return bytes(buffers['stdout']), bytes(buffers['stderr']), status
            finally:
                # Do not poll/reap the leader first: it may have exited while
                # an inherited pipe writer still owns the request group. The
                # unreaped leader reserves its PID until killpg + wait finish.
                if process.returncode is None:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()
