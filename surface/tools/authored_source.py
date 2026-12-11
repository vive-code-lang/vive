"""Captured authored files around the native frontend's module reader."""
from dataclasses import dataclass
from pathlib import Path
import re

from surface.tools.native_frontend import Diagnostic, Site, request
from surface.tools.source_file import open_regular


class SourceLines:
    """Map one-based parser sites to offsets in the original Unicode text."""

    def __init__(self, source):
        self.starts = [0, *(line.end() for line in re.finditer('\n', source))]

    def offset(self, token: Site):
        return self.starts[token.line - 1] + token.column - 1

    def offsets(self, span: tuple[Site, Site]):
        """Convert the first and last tokens to a half-open range."""
        first, last = span
        return self.offset(first), self.offset(last) + len(last.text)


@dataclass(frozen=True)
class Function:
    name: Site
    public: bool
    body_span: tuple[Site, Site] | None


@dataclass(frozen=True)
class Module:
    path: Path
    text: str
    name: str
    functions: dict
    imports: list

    @classmethod
    def from_outline(cls, path, source, outline):
        functions = {}
        for row in outline['functions']:
            token = Site(**row['name'])
            span = tuple(Site(**site) for site in row['body']) if row['body'] is not None else None
            functions[token.text] = Function(token, row['public'], span)
        return cls(path, source, outline['module'], functions, outline['imports'])


class Graph:
    """Lean resolves and parses imports; the publisher retains the bytes it checked."""

    def __init__(self, path, original, *, source=None, experimental_lexical=False,
                 experimental_failure_scopes=False):
        self.requested_entry = Path(path).absolute()
        self.entry = self.requested_entry.resolve()
        self.profile = 'readonly-bytes'
        self.options = dict(profile=self.profile, features={'experimental_lexical': experimental_lexical,
                                               'experimental_failure_scopes': experimental_failure_scopes})
        proposed = original.decode('utf-8') if source is None else source
        snapshot = request('authoring-graph', path=str(self.requested_entry), source=proposed, **self.options)
        self.capture = snapshot['capture']
        self.root = Module.from_outline(self.entry, proposed, snapshot['root'])
        self.files, self._sources = {}, {}
        for row in snapshot['files']:
            logical, actual = self.entry.parent/row['logical'], Path(row['path'])
            text = row['source']
            self.files[logical] = (actual, original if actual == self.entry else text.encode('utf-8'))
            self._sources[actual] = text

    def sources(self):
        return {path.relative_to(self.entry.parent).as_posix(): text for path, text in self._sources.items()}

    def source_files(self):
        return {logical.relative_to(self.entry.parent).as_posix(): self._sources[actual]
                for logical, (actual, _) in self.files.items()}

    def unchanged(self):
        for logical, (actual, data) in self.files.items():
            requested = self.requested_entry if logical == self.entry else logical
            try:
                if requested.resolve(strict=True) != actual:
                    return False
                with open_regular(actual) as (source, _):
                    if source.read(len(data)+1) != data:
                        return False
            except (OSError, RuntimeError):
                return False
        return True

    def selection(self, entry, library=None, *, expand=(), dependencies=False,
                  include_context=False, full_source=False):
        provider = {} if library is None else dict(provider=str(library.entry), providerInterface=library.interface)
        result = request('authoring-context', path=str(self.entry), capture=self.capture,
                       files={str(path): text for path, text in self._sources.items()}, entry=entry,
                       expand=list(expand), dependencies=dependencies, context=include_context,
                       full_source=full_source, **self.options, **provider)
        if not self.unchanged():
            raise Diagnostic(dict(code='S_STALE', message='source changed during checking',
                                  line=1, column=1, source=self.entry.name))
        return result
