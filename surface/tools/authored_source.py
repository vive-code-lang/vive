"""Captured authored files around the native frontend's module reader."""
from dataclasses import dataclass
from os.path import relpath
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


class CapturedFiles:
    """Keep both logical import paths and the physical sources to which they resolve."""

    profile = 'readonly-bytes'

    def __init__(self, path, original, rows):
        self.requested_entry = Path(path).absolute()
        self.entry = Path(rows[0]['path'])
        self.files, self._sources = {}, {}
        self._bundled = {}
        for row in rows:
            requested, actual = self.entry.parent/row['logical'], Path(row['path'])
            text = row['source']
            # A named value import and a file import can share the local
            # override path but select different files in the installation.
            logical = requested
            if logical in self.files and self.files[logical][0] != actual:
                logical = self.entry.parent / relpath(actual, self.entry.parent)
            self.files[logical] = (actual, original if actual == self.entry else text.encode('utf-8'))
            self._sources[actual] = text
            if 'fallbacks' in row and not requested.exists():
                root = self.entry.parent/row['moduleRoot'] if row['moduleRoot'] is not None else None
                self._bundled[logical] = (requested, tuple(map(Path, row['fallbacks'])), root)

    def sources(self):
        return {relpath(logical if logical in self._bundled else actual, self.entry.parent):
                self._sources[actual] for logical, (actual, _) in self.files.items()}

    def source_files(self, *, excluding=()):
        return {logical.relative_to(self.entry.parent).as_posix(): self._sources[actual]
                for logical, (actual, _) in self.files.items() if str(actual) not in excluding}

    def physical_files(self):
        return {str(path): text for path, text in self._sources.items()}

    def unchanged(self):
        for logical, (actual, data) in self.files.items():
            requested = self.requested_entry if logical == self.entry else logical
            try:
                if logical in self._bundled:
                    local, paths, root = self._bundled[logical]
                    if local.exists() or (root and not local.resolve().is_relative_to(root)):
                        return False
                    requested = next((p for p in paths if p.exists()), local)
                if requested.resolve(strict=True) != actual:
                    return False
                with open_regular(actual) as (source, _):
                    if source.read(len(data)+1) != data:
                        return False
            except (OSError, RuntimeError):
                return False
        return True

    def require_current(self):
        if not self.unchanged():
            raise Diagnostic(dict(code='S_STALE', message='source changed during checking',
                                  line=1, column=1, source=self.entry.name))


def _options(experimental_lexical, experimental_failure_scopes):
    return dict(profile=CapturedFiles.profile, features={
        'experimental_lexical': experimental_lexical,
        'experimental_failure_scopes': experimental_failure_scopes,
    })


def _provider(library):
    if library is None:
        return {}
    fields = dict(provider=str(library.entry))
    if library.interface is not None:
        fields['providerInterface'] = library.interface
    return fields


def checked_context(path, data, entry, library, expand, dependencies, output_format, *,
                    experimental_lexical, experimental_failure_scopes):
    """Select checked bodies and capture their sources in one compiler request."""
    source = data.decode('utf-8')
    result = request('authoring-context', path=Path(path).absolute(), source=source, entry=entry, snapshot=True,
                     expand=list(expand), dependencies=dependencies, context=output_format != 'source',
                     full_source=output_format != 'structured',
                     **_options(experimental_lexical, experimental_failure_scopes), **_provider(library))
    files = CapturedFiles(path, data, result['files'])
    files.require_current()
    return files, Source(source, result['imports']), result


class Graph(CapturedFiles):
    """A parseable snapshot with editable spans. Admission may still refuse it."""

    def __init__(self, path, original, *, source=None, providers=(), experimental_lexical=False,
                 experimental_failure_scopes=False):
        self.options = _options(experimental_lexical, experimental_failure_scopes)
        proposed = original.decode('utf-8') if source is None else source
        snapshot = request('authoring-graph', path=Path(path).absolute(), source=proposed,
                           providerFiles=list(map(str, providers)), **self.options)
        super().__init__(path, original, snapshot['files'])
        self.capture = snapshot['capture']
        self.infers_frame_providers = snapshot['profile'] == 'frame' and not providers
        self.inferred_providers = tuple(map(Path, snapshot.get('inferredProviders', ())))
        self.root = Module.from_outline(self.entry, proposed, snapshot['root'])

    def authoring_request(self, operation, entry, library=None, **fields):
        # The module reader restores a capture by physical path, including installed libraries.
        return request(operation, path=str(self.entry), capture=self.capture, entry=entry,
                       files=self.physical_files(),
                       **self.options, **_provider(library), **fields)

    def selection(self, entry, library=None, *, expand=(), dependencies=False,
                  include_context=False, full_source=False):
        result = self.authoring_request('authoring-context', entry, library, expand=list(expand),
                                        dependencies=dependencies, context=include_context,
                                        full_source=full_source)
        self.require_current()
        return result
