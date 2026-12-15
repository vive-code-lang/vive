"""Captured authored files around the native frontend's module reader."""
from dataclasses import dataclass
from os.path import normpath, relpath
from pathlib import Path
import re

from surface.tools.native_frontend import Diagnostic, Site, entry_path, request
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
class Source:
    text: str
    imports: list


@dataclass(frozen=True)
class Module(Source):
    path: Path
    name: str
    functions: dict

    @classmethod
    def from_outline(cls, path, source, outline):
        functions = {}
        for row in outline['functions']:
            token = Site(**row['name'])
            span = tuple(Site(**site) for site in row['body']) if row['body'] is not None else None
            functions[token.text] = Function(token, row['public'], span)
        return cls(source, outline['imports'], path, outline['module'], functions)


class CommandPaths:
    """Resolve command arguments while retaining spellings such as std/utf8."""

    def __init__(self, source, providers):
        self.directory = Path.cwd()
        self.names = (source, *providers)
        self.entry, *self.providers = (entry_path(name, self.directory) for name in self.names)

    def unchanged(self, targets):
        paths = [self.entry, *self.providers]
        return all(entry_path(name, self.directory) == path and path.resolve() == Path(target)
                   for name, path, target in zip(self.names, paths, targets, strict=True))


class CapturedFiles:
    """Keep both logical import paths and the physical sources to which they resolve."""

    profile = 'readonly-bytes'

    def __init__(self, paths, response, original=None):
        self.paths = paths
        self.rows = rows = response['files']
        self.requested_entry = paths.entry
        self.entry = Path(rows[0]['path'])
        self.providers = tuple(response['providers'])
        self.root = Source(rows[0]['source'], response['imports'])
        if original is None:
            original = self.root.text.encode('utf-8')
        self.files, self._sources = {}, {}
        self._bundled, self.redirects = {}, {}
        root = self.entry.parent
        local = {path for row in rows if 'library' not in row
                 for path in (root / row['logical'], Path(row['path']))}
        for row in rows:
            actual = Path(row['path'])
            text = row['source']
            # A local spelling or its target can share an installed logical name.
            logical = root / row['logical']
            if 'library' in row and logical in local:
                logical = root / relpath(actual, root)
            self.files[logical] = (actual, original if actual == self.entry else text.encode('utf-8'))
            self._sources[actual] = text
            requested = logical
            if 'library' in row:
                requested = Path(row['library'])
                self._bundled[logical] = requested
            if normpath(requested) != str(actual):
                scope = 'library' if 'library' in row else 'local'
                self.redirects.setdefault(scope, {})[row['logical']] = relpath(actual, requested.parent)

    def sources(self):
        return {relpath(logical if logical in self._bundled else actual, self.entry.parent):
                self._sources[actual] for logical, (actual, _) in self.files.items()}

    def source_files(self):
        return {logical.relative_to(self.entry.parent).as_posix(): self._sources[actual]
                for logical, (actual, _) in self.files.items()}

    def physical_files(self):
        return {str(path): text for path, text in self._sources.items()}

    def unchanged(self):
        if not self.paths.unchanged((self.entry, *self.providers)):
            return False
        for logical, (actual, data) in self.files.items():
            requested = self.requested_entry if logical == self.entry else logical
            try:
                requested = self._bundled.get(logical, requested)
                if requested.resolve(strict=True) != actual:
                    return False
                with open_regular(actual) as (source, _):
                    if source.read(len(data)+1) != data:
                        return False
            except (OSError, RuntimeError):
                return False
        return True

    def require_current(self, checked=None):
        matches = checked is None or (checked['files'] == self.rows and
                                       tuple(checked['providers']) == self.providers)
        if not matches or not self.unchanged():
            raise Diagnostic(dict(code='S_STALE', message='source changed during checking',
                                  line=1, column=1, source=self.entry.name))


def checked_context(paths, data, entry, expand, dependencies, output_format):
    """Select checked bodies and capture their sources in one compiler request."""
    result = request('authoring-context', path=paths.entry, source=data.decode('utf-8'), entry=entry,
                     expand=list(expand), dependencies=dependencies, context=output_format != 'source',
                     providerFiles=paths.providers)
    files = CapturedFiles(paths, result, data)
    files.require_current()
    return files, files.root, result


class Graph(CapturedFiles):
    """A parseable snapshot with editable spans. Admission may still refuse it."""

    def __init__(self, path, original, *, source=None, providers=(), query=request):
        self.query = query
        proposed = original.decode('utf-8') if source is None else source
        paths = CommandPaths(path, providers)
        snapshot = query('authoring-graph', path=paths.entry, source=proposed, providerFiles=paths.providers)
        super().__init__(paths, snapshot, original)
        self.root = Module.from_outline(self.entry, proposed, snapshot['root'])

    def selection(self, entry, library=None, *, expand=(), dependencies=False, include_context=False):
        result = self.query('authoring-context', path=str(self.entry), files=self.physical_files(),
                            entry=entry, expand=list(expand), dependencies=dependencies,
                            context=include_context, providerFiles=library.roots if library else [])
        # Validation may briefly resolve an import to a different file.
        self.require_current(result)
        return result
