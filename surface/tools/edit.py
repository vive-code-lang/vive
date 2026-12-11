#!/usr/bin/env python3
"""Capture, validate and publish edits of one Surface function body."""
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.tools.json_wire import encode
from surface.tools.authored_source import Graph, Module
from surface.tools.native_frontend import Diagnostic, request
from surface.tools.source_file import NotRegularFile, open_regular

PROFILE = 'scalar-0'


class EditError(Exception):
    def __init__(self, code, message):
        self.code = code
        super().__init__(message)


def revision(data):
    """Use Git's ordinary blob identity, without writing an object or a commit."""
    return subprocess.check_output(['git', 'hash-object', '--no-filters', '--stdin'],
                                   input=data, cwd=ROOT).decode().strip()


def source_graph(path, data, *, experimental_lexical=False, experimental_failure_scopes=False):
    graph = Graph(path, data, experimental_lexical=experimental_lexical,
                  experimental_failure_scopes=experimental_failure_scopes)
    if not graph.unchanged():
        raise EditError('E_STALE', 'source changed while capturing the module graph')
    return graph, graph.root


def source_revision(graph, entry):
    if not entry.imports:
        return revision(entry.text.encode('utf-8'))
    # Git identities cover exact source, including private bodies and unused imports.
    # A public API fingerprint cannot authorize a source edit.
    manifest = json.dumps(graph.sources(), sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return revision(b'vive-module-source-graph-v1\0' + manifest.encode('utf-8'))


def revision_scope(entry):
    return {'revision_scope': 'complete-module-source-graph'} if entry.imports else {}


def read_source(path):
    message = 'source must be a regular file with one hard link'
    if not stat.S_ISREG(path.lstat().st_mode):
        raise EditError('E_FILE', message)
    try:
        with open_regular(path) as (stream, info):
            if info.st_nlink != 1:
                raise EditError('E_FILE', message)
            data = stream.read()
    except NotRegularFile as error:
        raise EditError('E_FILE', message) from error
    return data, info


def body_span(source, entry, *, experimental_failure_scopes=False):
    outline = request('authoring-parse', path='', source=source,
                      experimental_failure_scopes=experimental_failure_scopes)
    return parsed_body_span(source, Module.from_outline(None, source, outline).functions, entry)


def parsed_body_span(source, functions, entry, *, selection_error=None):
    fn = functions.get(entry)
    if fn is None:
        raise EditError('E_ENTRY', selection_error or 'function does not exist')
    if fn.body_span is None:
        raise EditError('E_ENTRY', f'{entry} has no brace-delimited body. '
                        f'For a framed procedure, use ./dev edit inspect FILE {entry}')
    return SourceLines(source).offsets(fn.body_span)


class SourceLines:
    """Convert inclusive parser token positions to half-open authored-source ranges."""

    def __init__(self, source):
        self.starts = [0, *[i + 1 for i, char in enumerate(source) if char == '\n']]

    def offsets(self, span):
        first, last = span
        return (self.starts[first.line - 1] + first.column - 1,
                self.starts[last.line - 1] + last.column)


@contextmanager
def edit_lock():
    # All instances from this checkout cooperate on one stable sidecar inode.
    directory = ROOT / '.local/surface-edits'
    directory.mkdir(parents=True, exist_ok=True, mode=0o700)
    with (directory / 'write.lock').open('a+b') as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lock.fileno(), fcntl.LOCK_UN)


def stage(path, data, info):
    fd, name = tempfile.mkstemp(prefix='.' + path.name + '.edit-', dir=path.parent)
    temporary = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            os.fchmod(stream.fileno(), stat.S_IMODE(info.st_mode))
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        return temporary
    except BaseException:
        temporary.unlink(missing_ok=True)
        raise


def sync_directories(paths):
    try:
        for parent in dict.fromkeys(path.parent for path in paths):
            directory = os.open(parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
    except OSError as error:
        return dict(durability='unconfirmed', warning=str(error))
    return dict(durability='fsync-completed')


def publish_many(updates, verify):
    """Stage every replacement before publication. Cooperating writers hold edit_lock."""
    pending, originals, installed = {}, {}, []
    try:
        for path, (before, after, info) in updates.items():
            pending[path] = stage(path, after, info)
            if len(updates) > 1:
                originals[path] = stage(path, before, info)
        verify()
        try:
            for path, temporary in pending.items():
                os.replace(temporary, path)
                installed.append(path)
        except OSError as error:
            failures = []
            for path in reversed(installed):
                original = originals.pop(path)
                try:
                    os.replace(original, path)
                except OSError as recovery:
                    failures.append(f'{path} still changed, original at {original} ({recovery})')
            if failures:
                raise OSError(f'{error}. ' + '. '.join(failures)) from error
            raise
        return sync_directories(installed)
    finally:
        for path in (*pending.values(), *originals.values()):
            path.unlink(missing_ok=True)


def publish(path, updated, info, verify):
    return publish_many({path: (None, updated, info)}, verify)


@dataclass(frozen=True)
class BodyReplacement:
    text: str
    open_comment: bool

    @classmethod
    def parse(cls, body, *, experimental_failure_scopes=False):
        open_comment = request('authoring-fragment', path='', source=body, reportBoundary=True,
                               experimental_failure_scopes=experimental_failure_scopes)
        return cls(body, open_comment)

    def splice(self, source, start, end):
        suffix = source[end:]
        continued = self.open_comment and suffix.partition('\n')[0].strip(' \t\r')
        separator = '\n' if continued else ''
        return source[:start] + self.text + separator + suffix


class BodySource:
    """Keep the original file and both import graphs available until publication."""

    def __init__(self, path):
        self.path = Path(path)
        self.data, self.info = read_source(self.path)
        self.graph, self.root = source_graph(self.path, self.data)

    def span(self, entry):
        return parsed_body_span(self.root.text, self.root.functions, entry)

    def propose(self, replacement, span):
        source = replacement.splice(self.root.text, *span)
        return Graph(self.path, self.data, source=source)

    def publish(self, proposed, *, recheck_provider=None):
        def verify():
            if recheck_provider:
                recheck_provider()
            data, now = read_source(self.path)
            if (data != self.data or not os.path.samestat(now, self.info)
                    or now.st_mtime_ns != self.info.st_mtime_ns
                    or not self.graph.unchanged() or not proposed.unchanged()):
                raise EditError('E_STALE', 'source changed during validation; edit not published')

        return publish(self.path, proposed.root.text.encode('utf-8'), self.info, verify)


def inspect(path, entry):
    source = BodySource(path)
    start, end = source.span(entry)
    result = dict(profile=PROFILE, entry=entry, revision=source_revision(source.graph, source.root),
                  body=source.root.text[start:end], core_admission='not-run', **revision_scope(source.root))
    try:
        result['profile'] = source.graph.selection(entry)['profile']
        result['validation'] = 'surface-check-passed'
    except Diagnostic as error:
        result.update(validation='surface-check-failed', diagnostic=error.record())
    return encode(result)


def apply(path, entry, expected, body):
    replacement = BodyReplacement.parse(body)
    with edit_lock():
        source = BodySource(path)
        if source_revision(source.graph, source.root) != expected:
            raise EditError('E_STALE', 'source changed; inspect it again before editing')
        proposed = source.propose(replacement, source.span(entry))
        proposed.selection(entry)
        new_revision = source_revision(proposed, proposed.root)
        durability = source.publish(proposed)
        return dict(status='applied', revision=new_revision, validation='surface-check-passed',
                    core_admission='not-run', **durability, **revision_scope(proposed.root))


def main(argv=None):
    from surface.tools import edit_command
    # Direct script callers receive exit 2 for both refusals and tool failures.
    return 2 if edit_command.main(argv) else 0


if __name__ == '__main__':
    raise SystemExit(main())
