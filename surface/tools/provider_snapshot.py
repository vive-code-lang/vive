"""Checked Core declarations and their source closure for edits and native builds."""
from dataclasses import dataclass, field
import json
from pathlib import Path

from surface.tools.core_interface import read_projection
from surface.tools.core_declarations import source_layout, validate_interface
from surface.tools.edit import EditError, revision
from surface.tools.source_file import open_regular

MAX_FILES = 128
MAX_BYTES = 4 * 1024 * 1024


@dataclass(frozen=True)
class SourceClosure:
    requests: tuple[Path, ...]
    roots: tuple[str, ...]
    sources: tuple[tuple[str, str], ...]
    revision: str
    aliases: tuple[tuple[str, str], ...] = field(default=(), kw_only=True)
    module_roots: tuple[str, ...] = field(default=(), kw_only=True)

    @property
    def requested(self):
        return self.requests[0]

    @property
    def entry(self):
        return self.roots[0]

    def check_bytes(self):
        """Check captured files, without guessing how Core resolves imports."""
        try:
            for requested, root in zip(self.requests, self.roots, strict=True):
                if str(requested.resolve(strict=True)) != root:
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

    def require_current(self, *, mode='checked', **query):
        # Re-run Core's loader too: a symlinked import can change while the old
        # target and its bytes still exist. A bytes-only check would miss that.
        if mode == 'checked':
            read = capture
        elif mode == 'sources':
            read = capture_sources
        else:
            raise ValueError('provider recheck must be checked or sources')
        current = read(*self.requests, **query)
        if (current.revision != self.revision or current.roots != self.roots
                or current.sources != self.sources or current.aliases != self.aliases):
            raise EditError('E_STALE', 'Core provider closure changed; inspect again')
        return current


def identify_sources(requests, roots, sources, *, aliases=(), module_roots=()):
    """Identify the ordered sources and redirected imports without reopening files."""
    identity = dict(entry=roots[0], sources=sources)
    if len(roots) > 1:
        identity['roots'] = roots
    if aliases:
        identity['aliases'] = aliases
    manifest = json.dumps(identity, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')
    return SourceClosure(requests, roots, sources, revision(b'vive-core-provider-source-v1\0' + manifest),
                         aliases=aliases, module_roots=module_roots)


def decode_sources(requested, envelope, *, additional=()):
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
    roots = envelope.get('roots', [entry])
    if (not isinstance(roots, list) or roots[:1] != [entry] or
            any(not isinstance(path, str) or path not in files for path in roots)):
        raise ValueError('provider roots must name loaded sources starting with the entry')
    requests = tuple(Path(p).absolute() for p in (requested, *additional))
    aliases, module_roots = source_layout(envelope, files)
    result = identify_sources(requests, tuple(roots), tuple(files.items()),
                              aliases=aliases, module_roots=module_roots)
    result.check_bytes()
    return result


def decode(requested, envelope, *, additional=()):
    closure = decode_sources(requested, envelope, additional=additional)
    return ProviderSnapshot(**vars(closure), interface=validate_interface(envelope.get('interface')))


def capture(source, *additional, **query):
    envelope = read_projection(source, *additional, projection='snapshot', **query)
    return decode(source, envelope, additional=additional)


def capture_for(graph, **query):
    """Check the selected providers independently against the client's captured files."""
    library = capture(*graph.paths.providers, **query)
    files = graph.physical_files()
    if library.roots != graph.providers or any(files.get(path) != text for path, text in library.sources):
        raise EditError('E_STALE', 'Core provider changed during source capture')
    return library


def capture_sources(source, *additional, **query):
    """Identity evidence only; this result carries no checked declarations."""
    envelope = read_projection(source, *additional, projection='sources', **query)
    return decode_sources(source, envelope, additional=additional)
