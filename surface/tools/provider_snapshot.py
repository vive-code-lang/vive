"""Experimental source-bound Core metadata for checked edit transactions."""
from dataclasses import dataclass
import json
from pathlib import Path

from surface.compiler.core_interface import read_projection
from surface.compiler.declarations import validate_interface
from surface.tools.edit import EditError, revision
from surface.tools.source_file import open_regular

SCRIPT = Path(__file__).with_suffix('.lean')
SOURCE_SCRIPT = Path(__file__).with_name('provider_sources.lean')
MAX_FILES = 128
MAX_BYTES = 4 * 1024 * 1024


@dataclass(frozen=True)
class SourceClosure:
    requested: Path
    entry: str
    sources: tuple
    revision: str

    def check_bytes(self):
        """Check captured files, without guessing how Core resolves imports."""
        try:
            if str(self.requested.resolve(strict=True)) != self.entry:
                raise OSError('provider entry changed')
            for name, text in self.sources:
                path = Path(name)
                with open_regular(path) as (stream, _):
                    current = stream.read(MAX_BYTES + 1)
                if str(path.resolve(strict=True)) != name or current != text.encode('utf-8'):
                    raise OSError('provider source changed')
        except OSError as error:
            raise EditError('E_STALE', 'Core provider source changed during validation') from error

@dataclass(frozen=True)
class ProviderSnapshot(SourceClosure):
    interface: dict

    def require_current(self, *, lake=None, mode='checked', engine='interpreted', batch=None):
        # Re-run Core's loader too: a symlinked import can change while the old
        # target and its bytes still exist. A bytes-only check would miss that.
        if mode == 'checked':
            current = capture(self.requested, lake=lake, engine=engine, batch=batch)
        elif mode == 'sources':
            current = capture_sources(self.requested, lake=lake, engine=engine, batch=batch)
        else:
            raise ValueError('provider recheck must be checked or sources')
        if (current.revision != self.revision or current.entry != self.entry
                or current.sources != self.sources):
            raise EditError('E_STALE', 'Core provider closure changed; inspect again')
        return current


def decode_sources(requested, envelope):
    if (not isinstance(envelope, dict) or type(envelope.get('version')) is not int
            or envelope['version'] != 1):
        raise ValueError('unsupported provider snapshot envelope')
    entry, rows = envelope.get('entry'), envelope.get('sources')
    if not isinstance(entry, str) or not Path(entry).is_absolute():
        raise ValueError('provider snapshot requires a canonical entry path')
    if not isinstance(rows, list) or not 1 <= len(rows) <= MAX_FILES:
        raise ValueError('provider snapshot source count exceeds its bounded profile')
    files, size = {}, 0
    for row in rows:
        if (not isinstance(row, list) or len(row) != 2
                or any(not isinstance(value, str) for value in row)):
            raise ValueError('malformed provider source record')
        name, text = row
        if not Path(name).is_absolute() or name in files:
            raise ValueError('provider source paths must be absolute and distinct')
        size += len(text.encode('utf-8'))
        if size > MAX_BYTES:
            raise ValueError('provider snapshot source bytes exceed its bounded profile')
        files[name] = text
    if rows[0][0] != entry:
        raise ValueError('provider snapshot entry must be the first loaded source')
    manifest = json.dumps(dict(entry=entry, sources=rows), ensure_ascii=False,
                          sort_keys=True, separators=(',', ':')).encode('utf-8')
    result = SourceClosure(Path(requested).absolute(), entry, tuple(files.items()),
                           revision(b'vive-core-provider-source-v1\0' + manifest))
    result.check_bytes()
    return result


def decode(requested, envelope):
    closure = decode_sources(requested, envelope)
    return ProviderSnapshot(**vars(closure), interface=validate_interface(envelope.get('interface')))


def capture(source, *, lake=None, engine='interpreted', batch=None):
    requested = Path(source).absolute()
    if engine == 'compiled':
        return decode(requested, read_projection(requested, lake=lake, engine=engine, projection='snapshot', batch=batch))
    if engine != 'interpreted':
        raise ValueError('Core declaration engine must be interpreted or compiled')
    return decode(requested, read_projection(requested, lake=lake, script=SCRIPT, batch=batch))


def capture_sources(source, *, lake=None, engine='interpreted', batch=None):
    """Identity evidence only; this result carries no checked declarations."""
    requested = Path(source).absolute()
    if engine == 'compiled':
        return decode_sources(requested, read_projection(requested, lake=lake, engine=engine, projection='sources', batch=batch))
    if engine != 'interpreted':
        raise ValueError('Core declaration engine must be interpreted or compiled')
    return decode_sources(requested, read_projection(requested, lake=lake, script=SOURCE_SCRIPT,
                                               dependency='Vive.Source.Module', batch=batch))
