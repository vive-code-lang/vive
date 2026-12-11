"""Internal complete observations; no query execution or public basis.

The caller supplies a decoded query envelope. This validates its bounded shape,
captures immutable data and checks files; it does not authenticate the producer
or prove nested Core metadata semantics. Import-edge freshness needs a second
checked loader observation, not check_bytes alone.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import posixpath

from surface.tools.core_declarations import source_layout, validate_interface
from surface.tools.source_file import open_regular

MAX_FILES = 128
MAX_BYTES = 4 * 1024 * 1024
MAX_INTERFACE_BYTES = 32 * 1024 * 1024


class SnapshotUnavailable(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def _fail(reason):
    raise SnapshotUnavailable(reason)


def _limit(value, ceiling):
    if type(value) is not int or not 0 <= value <= ceiling:
        raise ValueError('snapshot limit must be an integer within its hard ceiling')


def _path(name):
    if (type(name) is not str or not name or '\0' in name or not Path(name).is_absolute()
            or str(Path(name)) != name or posixpath.normpath(name) != name):
        _fail('snapshot-schema')
    try:
        if str(Path(name).resolve(strict=True)) != name:
            _fail('snapshot-schema')
    except SnapshotUnavailable:
        raise
    except (OSError,RuntimeError) as error:
        raise SnapshotUnavailable('provider-changed') from error
    except ValueError as error:
        raise SnapshotUnavailable('snapshot-schema') from error
    return name


def _interface(value):
    try:
        validate_interface(value)
        # json.dumps detects cycles and nonfinite values. A separate type walk
        # rejects Python-only tuples, object subclasses and non-string keys
        # that an encoder might otherwise coerce to different JSON values.
        raw = json.dumps(value,sort_keys=True,separators=(',',':'),
                         ensure_ascii=False,allow_nan=False).encode('utf-8')
        pending = [value]
        while pending:
            item = pending.pop()
            if type(item) is dict:
                if any(type(key) is not str for key in item):
                    _fail('snapshot-schema')
                pending.extend(item.values())
            elif type(item) is list:
                pending.extend(item)
            elif type(item) is float:
                # The approved projection emits integer JSON numbers. Generic
                # float parsing can already have rounded distinct fractions.
                # Reject the entire observation until a lossless codec qualifies.
                _fail('snapshot-profile')
            elif item is not None and type(item) not in (str,int,bool):
                _fail('snapshot-schema')
    except SnapshotUnavailable:
        raise
    except (TypeError,ValueError,RuntimeError,UnicodeError,RecursionError) as error:
        raise SnapshotUnavailable('snapshot-schema') from error
    if len(raw) > MAX_INTERFACE_BYTES:
        _fail('snapshot-budget')
    return raw


@dataclass(frozen=True)
class SnapshotObservation:
    requested: str
    entry: str
    sources: tuple
    _interface_bytes: bytes
    aliases: tuple = ()
    module_roots: tuple = ()

    @property
    def interface(self):
        """Return a fresh copy; no caller can rewrite the captured baseline."""
        return json.loads(self._interface_bytes)

    def check_bytes(self):
        """Check original paths/texts only; never resolve the import graph."""
        try:
            if str(Path(self.requested).resolve(strict=True)) != self.entry:
                _fail('provider-changed')
            for name,text in self.sources:
                path = Path(name)
                expected = text.encode('utf-8')
                if str(path.resolve(strict=True)) != name:
                    _fail('provider-changed')
                with open_regular(path) as (stream, _):
                    current = stream.read(len(expected)+1)
                if current != expected or str(path.resolve(strict=True)) != name:
                    _fail('provider-changed')
            if str(Path(self.requested).resolve(strict=True)) != self.entry:
                _fail('provider-changed')
        except (OSError,RuntimeError) as error:
            raise SnapshotUnavailable('provider-changed') from error

    def require_same(self, current):
        """Compare complete observations without refreshing this baseline."""
        if type(current) is not SnapshotObservation:
            _fail('snapshot-schema')
        self.check_bytes()
        current.check_bytes()
        if (self.requested != current.requested or self.entry != current.entry
                or self.sources != current.sources or self.aliases != current.aliases
                or self.module_roots != current.module_roots
                or self._interface_bytes != current._interface_bytes):
            _fail('provider-changed')


def decode_snapshot(requested, envelope, *, max_files=MAX_FILES, max_bytes=MAX_BYTES):
    """Capture one complete envelope; failure returns no partial observation."""
    _limit(max_files, MAX_FILES); _limit(max_bytes, MAX_BYTES)
    if (type(envelope) is not dict or envelope.keys() - {'aliases','moduleRoots'} != {'version','entry','sources','interface'}
            or type(envelope['version']) is not int or envelope['version'] != 1):
        _fail('snapshot-schema')
    rows = envelope['sources']
    if type(rows) is not list or not rows:
        _fail('snapshot-schema')
    if len(rows) > max_files:
        _fail('snapshot-budget')
    entry = _path(envelope['entry'])
    sources, seen, total = [], set(), 0
    for row in rows:
        if type(row) is not list or len(row) != 2 or any(type(x) is not str for x in row):
            _fail('snapshot-schema')
        name,text = row
        if name in seen:
            _fail('snapshot-schema')
        seen.add(name)
        try:
            total += len(text.encode('utf-8'))
        except UnicodeError as error:
            raise SnapshotUnavailable('snapshot-schema') from error
        if total > max_bytes:
            _fail('snapshot-budget')
        sources.append((_path(name),text))
    if sources[0][0] != entry:
        _fail('snapshot-schema')
    interface = _interface(envelope['interface'])
    try:
        aliases, module_roots = source_layout(envelope, seen)
        requested = str(Path(requested).absolute())
        if '\0' in requested:
            _fail('snapshot-schema')
    except (TypeError,ValueError) as error:
        raise SnapshotUnavailable('snapshot-schema') from error
    observation = SnapshotObservation(requested,entry,tuple(sources),interface,aliases,module_roots)
    observation.check_bytes()
    return observation
