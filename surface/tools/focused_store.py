"""Task-owned Linux snapshot storage, not worker/presenter provenance.

One process writes. The atomic replace is the publication point; a subsequent
directory-fsync OSError records uncertain durability without claiming rollback.
Imports name code dependencies, not approval of whatever checkout bytes loaded.
"""
import base64
import binascii
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys

from surface.tools import focused_delivery as delivery

SCHEMA = 'custody-file-store/0'
SNAPSHOT = 'snapshot.json'
MAX_OBJECTS = 128
MAX_BYTES = 1048576
MAX_SNAPSHOT = 4*((MAX_BYTES+2)//3) + MAX_OBJECTS*128 + 512
READ_FLAGS = (os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK) if sys.platform == 'linux' else None
DIRECTORY_FLAGS = (READ_FLAGS | os.O_DIRECTORY) if sys.platform == 'linux' else None


def _need(value, reason='store-write'):
    if not value:
        raise delivery.DeliveryUnavailable('store', reason)


def _limits(objects, size):
    _need(type(objects) is int and 0 <= objects <= MAX_OBJECTS and
          type(size) is int and 0 <= size <= MAX_BYTES)


def _identity(info):
    return info.st_dev, info.st_ino


def _directory(info):
    _need(stat.S_ISDIR(info.st_mode) and info.st_uid == os.geteuid() and
          stat.S_IMODE(info.st_mode) == 0o700)


def _regular(info):
    _need(stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid() and
          stat.S_IMODE(info.st_mode) == 0o600 and info.st_nlink == 1 and
          0 < info.st_size <= MAX_SNAPSHOT)


def _encode(memory):
    def rows(values):
        return [dict(digest=digest, bytes=len(raw), base64=base64.b64encode(raw).decode('ascii'))
                for digest, raw in sorted(values.items())]
    body = dict(schema=SCHEMA, max_objects=memory.max_objects, max_bytes=memory.max_bytes,
                object_count=len(memory._wires)+len(memory._receipts),
                decoded_bytes=sum(map(len, memory._wires.values()))+sum(map(len, memory._receipts.values())),
                wires=rows(memory._wires), receipts=rows(memory._receipts))
    raw = json.dumps(body, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')+b'\n'
    ceiling = 4*((memory.max_bytes+2)//3) + memory.max_objects*128 + 512
    _need(len(raw) <= ceiling <= MAX_SNAPSHOT)
    return raw


def _decode(raw):
    _need(type(raw) is bytes and 0 < len(raw) <= MAX_SNAPSHOT and raw.endswith(b'\n') and raw.count(b'\n') == 1)
    def pairs(rows):
        value = {}
        for key, item in rows:
            _need(key not in value)
            value[key] = item
        return value
    def refuse(_):
        raise delivery.DeliveryUnavailable('store', 'store-write')
    def integer(text):
        _need(len(text) <= 8)
        return int(text)
    try:
        value = json.loads(raw.decode('ascii'), object_pairs_hook=pairs,
            parse_int=integer, parse_float=refuse, parse_constant=refuse)
        _need(type(value) is dict and set(value) == {'schema', 'max_objects', 'max_bytes', 'object_count', 'decoded_bytes', 'wires', 'receipts'} and
              value['schema'] == SCHEMA)
        _limits(value['max_objects'], value['max_bytes'])
        _need(type(value['object_count']) is int and 0 <= value['object_count'] <= value['max_objects'] and
              type(value['decoded_bytes']) is int and 0 <= value['decoded_bytes'] <= value['max_bytes'])
        memory = delivery.MemoryStore(max_objects=value['max_objects'], max_bytes=value['max_bytes'])
        count = total = 0
        for key, target, ceiling in [('wires', memory._wires, delivery.MAX_WIRE),
                                      ('receipts', memory._receipts, delivery.MAX_RECEIPT)]:
            rows = value[key]
            _need(type(rows) is list and len(rows) <= value['max_objects'])
            previous = None
            for row in rows:
                _need(type(row) is dict and set(row) == {'digest', 'bytes', 'base64'})
                digest, encoded, size = row['digest'], row['base64'], row['bytes']
                _need(type(digest) is str and len(digest) == 64 and re.fullmatch('[0-9a-f]{64}', digest) is not None and
                      (previous is None or previous < digest) and type(size) is int and 0 < size <= ceiling and
                      type(encoded) is str and encoded.isascii() and len(encoded) <= 4*((ceiling+2)//3))
                data = base64.b64decode(encoded, validate=True)
                _need(len(data) == size and base64.b64encode(data).decode('ascii') == encoded and
                      hashlib.sha256(data).hexdigest() == digest)
                count += 1; total += len(data)
                _need(count <= value['max_objects'] and total <= value['max_bytes'])
                target[digest] = data; previous = digest
        _need(count == value['object_count'] and total == value['decoded_bytes'])
        _need(raw == _encode(memory))
        return memory
    except delivery.DeliveryUnavailable:
        raise
    except (UnicodeError, ValueError, TypeError, KeyError, RecursionError, OverflowError, binascii.Error) as error:
        raise delivery.DeliveryUnavailable('store', 'store-write') from error


class FileStore:
    """One canonical catalog; hidden transactions reuse qualified memory logic.

    create=True requires a new directory. Reopen recognizes exactly snapshot.json.
    No eviction, recovery service, multi-writer locking or general memory sandbox.
    Use close()/a context manager to release this instance's directory descriptor.
    """
    def __init__(self, directory, *, create=False, max_objects=None, max_bytes=None):
        self._fd = None
        self._raw = self._inode = self._memory = None
        self.durability_confirmed = False
        self.durability_error = None
        self.durability_status = 'not-confirmed'
        self.cleanup_error = None
        try:
            _need(sys.platform == 'linux')
            self._path = Path(directory).absolute()
            _need(type(create) is bool and self._path.resolve() == self._path)
            if create:
                _need(not self._path.exists() and not self._path.is_symlink())
                parent = self._path.parent
                _need(parent.resolve(strict=True) == parent and parent.is_dir())
                objects = MAX_OBJECTS if max_objects is None else max_objects
                size = MAX_BYTES if max_bytes is None else max_bytes
                _limits(objects, size)
                os.mkdir(self._path, 0o700)
                # Persist the new directory's name as well as its later contents.
                parent_fd = os.open(parent, DIRECTORY_FLAGS)
                try:
                    os.fsync(parent_fd)
                finally:
                    os.close(parent_fd)
            self._fd = os.open(self._path, DIRECTORY_FLAGS)
            info = os.fstat(self._fd); _directory(info); self._directory_inode = _identity(info)
            self._check_directory()
            if create:
                _need(os.listdir(self._fd) == [])
                memory = delivery.MemoryStore(max_objects=objects, max_bytes=size)
                self._persist(_encode(memory), memory)
            else:
                _need(set(os.listdir(self._fd)) == {SNAPSHOT})
                raw, inode = self._read_file(SNAPSHOT)
                memory = _decode(raw)
                _need((max_objects is None or type(max_objects) is int and max_objects == memory.max_objects) and
                      (max_bytes is None or type(max_bytes) is int and max_bytes == memory.max_bytes))
                self._raw, self._inode, self._memory = raw, inode, memory
                self.durability_status = 'reopened-no-fsync-confirmation'
        except BaseException as error:
            self.close()
            if isinstance(error, (KeyboardInterrupt, SystemExit, delivery.DeliveryUnavailable)):
                raise
            raise delivery.DeliveryUnavailable('store', 'store-write') from error

    @property
    def max_objects(self):
        return self._memory.max_objects

    @property
    def max_bytes(self):
        return self._memory.max_bytes

    def _check_directory(self):
        _need(self._fd is not None)
        opened = os.fstat(self._fd); current = self._path.lstat()
        _directory(opened); _directory(current)
        _need(_identity(opened) == self._directory_inode == _identity(current) and
              self._path.resolve(strict=True) == self._path)

    def _read_file(self, name):
        fd = os.open(name, READ_FLAGS, dir_fd=self._fd)
        try:
            info = os.fstat(fd); _regular(info)
            chunks = []; total = 0
            while True:
                chunk = os.read(fd, min(65536, MAX_SNAPSHOT+1-total))
                if not chunk: break
                chunks.append(chunk); total += len(chunk)
                _need(total <= MAX_SNAPSHOT)
            current = os.stat(name, dir_fd=self._fd, follow_symlinks=False)
            _regular(current)
            _need(_identity(info) == _identity(current) and total == info.st_size == current.st_size)
            return b''.join(chunks), _identity(info)
        finally:
            os.close(fd)

    def _guard(self, temporary=None):
        self._check_directory()
        expected = set() if self._raw is None else {SNAPSHOT}
        if temporary is not None: expected.add(temporary)
        _need(set(os.listdir(self._fd)) == expected)
        if self._raw is not None:
            raw, inode = self._read_file(SNAPSHOT)
            _need(raw == self._raw and inode == self._inode)

    def _remove_own_temporary(self, name, inode):
        try:
            current = os.stat(name, dir_fd=self._fd, follow_symlinks=False)
            # Never remove a substituted path or another directory member.
            _need(stat.S_ISREG(current.st_mode) and current.st_uid == os.geteuid() and _identity(current) == inode)
            os.unlink(name, dir_fd=self._fd)
        except FileNotFoundError:
            pass
        except Exception as error:
            self.cleanup_error = dict(type=type(error).__name__, message=str(error), temporary=name)

    def _persist(self, raw, memory):
        self._guard()
        name = '.snapshot-'+secrets.token_hex(12)+'.tmp'
        inode = None
        try:
            fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK,
                         0o600, dir_fd=self._fd)
            try:
                info = os.fstat(fd)
                _need(stat.S_ISREG(info.st_mode) and info.st_uid == os.geteuid() and
                      stat.S_IMODE(info.st_mode) == 0o600 and info.st_nlink == 1)
                inode = _identity(info)
                offset = 0
                while offset < len(raw):
                    size = os.write(fd, raw[offset:]); _need(size > 0); offset += size
                os.fsync(fd)
            finally:
                os.close(fd)
            readback, read_inode = self._read_file(name)
            _need(readback == raw and read_inode == inode, 'store-readback')
            self._guard(temporary=name)
            # Single-process writer: this atomic replace publishes the snapshot.
            os.replace(name, SNAPSHOT, src_dir_fd=self._fd, dst_dir_fd=self._fd)
            name = None
            self._raw, self._inode, self._memory = raw, inode, memory
            self.durability_confirmed = False
            self.durability_error = None
            self.durability_status = 'published-durability-unconfirmed'
            try:
                os.fsync(self._fd)
            except OSError as error:
                self.durability_error = dict(type=type(error).__name__, errno=error.errno, message=str(error))
            else:
                self.durability_confirmed = True
                self.durability_status = 'published-fsync-confirmed-on-this-host'
        finally:
            if name is not None and inode is not None:
                self._remove_own_temporary(name, inode)

    def begin(self):
        try:
            self._guard()
            return self._memory.begin()
        except delivery.DeliveryUnavailable:
            raise
        except Exception as error:
            raise delivery.DeliveryUnavailable('store', 'store-write') from error

    def commit(self, transaction):
        try:
            self._guard()
            # Validate the original staged readback state, then use the qualified
            # MemoryStore commit logic on an unpublished candidate memory state.
            _need(type(transaction) is delivery._Transaction and transaction._owner is self._memory and
                  not transaction._done and transaction._wire_read and transaction._receipt_read and
                  len(transaction._wire) == len(transaction._receipt) == 1)
            candidate = delivery.MemoryStore(max_objects=self.max_objects, max_bytes=self.max_bytes)
            candidate._wires, candidate._receipts = dict(self._memory._wires), dict(self._memory._receipts)
            staged = candidate.begin()
            for digest, data in transaction._wire.items(): staged.write_wire(digest, data)
            for digest, data in transaction._receipt.items(): staged.write_receipt(digest, data)
            for digest in transaction._wire: staged.read_wire(digest)
            for digest in transaction._receipt: staged.read_receipt(digest)
            candidate.commit(staged)
            self._persist(_encode(candidate), candidate)
            transaction._done = True
        except delivery.DeliveryUnavailable:
            raise
        except Exception as error:
            raise delivery.DeliveryUnavailable('store', 'store-write') from error

    def _read(self, kind, digest):
        try:
            self._guard()
            return getattr(self._memory, 'read_'+kind)(digest)
        except (KeyError, delivery.DeliveryUnavailable):
            raise
        except Exception as error:
            raise delivery.DeliveryUnavailable('store', 'store-readback') from error

    def read_wire(self, digest):
        return self._read('wire', digest)

    def read_receipt(self, digest):
        return self._read('receipt', digest)

    def close(self):
        fd, self._fd = self._fd, None
        if fd is not None:
            try: os.close(fd)
            except OSError: pass

    def __enter__(self):
        self._guard(); return self

    def __exit__(self, *unused):
        self.close()
