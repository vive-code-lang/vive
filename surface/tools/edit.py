#!/usr/bin/env python3
"""Experimental source-revision-checked edits of one scalar function body."""
import argparse
from contextlib import contextmanager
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
from surface.compiler.json_wire import encode
from surface.compiler.frontend import Diagnostic, Parser, Token, PROFILE
from surface.compiler.modules import Graph
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE, SourceProfile
from surface.tools.source_file import NotRegularFile, open_regular


class EditError(Exception):
    def __init__(self, code, message):
        self.code = code
        super().__init__(message)


def revision(data):
    """Use Git's ordinary blob identity, without writing an object or a commit."""
    return subprocess.check_output(['git', 'hash-object', '--no-filters', '--stdin'],
                                   input=data, cwd=ROOT).decode().strip()


def source_graph(path, data, *, experimental_lexical=False, experimental_failure_scopes=False):
    graph = Graph(path, source=data.decode('utf-8'), experimental_lexical=experimental_lexical,
                  experimental_failure_scopes=experimental_failure_scopes)
    entry = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
    if graph.files[graph.entry][1] != data or not graph.unchanged():
        raise EditError('E_STALE', 'source changed while capturing the module graph')
    return graph, entry


def source_revision(graph, entry):
    if not entry.parser.imports:
        return revision(entry.text.encode('utf-8'))
    # Git identities cover exact source, including private bodies and unused imports.
    # A public API fingerprint cannot authorize a source edit.
    manifest = json.dumps(graph.sources(), sort_keys=True, separators=(',', ':'), ensure_ascii=False)
    return revision(b'vive-module-source-graph-v1\0' + manifest.encode('utf-8'))


def revision_scope(entry):
    return {'revision_scope': 'complete-module-source-graph'} if entry.parser.imports else {}


def read_source(path):
    message = 'source must be a regular file with one hard link'
    if not stat.S_ISREG(path.lstat().st_mode):
        raise EditError('E_FILE', message)
    try:
        with open_regular(path) as (stream, info):
            if info.st_nlink != 1:
                raise EditError('E_FILE', message)
            data = stream.read(65537)
    except NotRegularFile as error:
        raise EditError('E_FILE', message) from error
    if len(data) > 65536:
        raise EditError('E_LIMIT', 'source exceeds 64 KiB')
    return data, info


def body_span(source, entry, *, experimental_failure_scopes=False):
    parser_type = Parser
    if experimental_failure_scopes:
        from surface.compiler.failure_scopes import _Parser as parser_type
    parser = parser_type(source, allow_imports=True,
                         experimental_byte_views=DEFAULT_SOURCE_PROFILE is SourceProfile.READONLY_BYTES)
    _, _, functions = parser.parse()
    fn = functions.get(entry)
    if fn is None:
        raise EditError('E_ENTRY', 'function does not exist')
    if fn.body is None:
        raise EditError('E_ENTRY', 'function is a binding declaration with no editable body')
    start = next(i for i, token in enumerate(parser.tokens) if token is fn.token)
    opening = next(i for i in range(start, len(parser.tokens)) if parser.tokens[i].text == '{')
    depth = 0
    for closing in range(opening, len(parser.tokens)):
        text = parser.tokens[closing].text
        depth += (text == '{') - (text == '}')
        if depth == 0:
            break
    return span_offsets(source, (parser.tokens[opening], parser.tokens[closing]))


def span_offsets(source, span):
    """Convert accepted parse tokens to authored offsets without a second parse."""
    opening, closing = span
    lines = [0, *[i+1 for i, char in enumerate(source) if char == '\n']]
    def offset(token):
        return lines[token.line-1] + token.column-1
    return offset(opening), offset(closing)+1


def inspect(path, entry):
    data, _ = read_source(path)
    source = data.decode('utf-8')
    start, end = body_span(source, entry)
    graph, root = source_graph(path, data)
    result = dict(profile=PROFILE, entry=entry, revision=source_revision(graph, root), body=source[start:end],
                  core_admission='not-run', **revision_scope(root))
    try:
        checked = graph.check(root)
        result['profile'] = checked.interface_profile((checked.functions[entry],))
        result['validation'] = 'surface-check-passed'
    except Diagnostic as error:
        result.update(validation='surface-check-failed', diagnostic=error.record())
    return encode(result)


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


def publish(path, updated, info, verify):
    """Publish one file after the caller's final checks, under edit_lock."""
    fd, temporary = tempfile.mkstemp(prefix='.' + path.name + '.edit-', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as stream:
            os.fchmod(stream.fileno(), stat.S_IMODE(info.st_mode))
            stream.write(updated)
            stream.flush()
            os.fsync(stream.fileno())
        verify()
        os.replace(temporary, path)
        # Publication already happened if the following durability check fails.
        try:
            directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
        except OSError as error:
            return dict(durability='unconfirmed', warning=str(error))
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)
    return dict(durability='fsync-completed')


def apply(path, entry, expected, body):
    # Parsing one block to EOF prevents injecting sibling declarations.
    fragment = Parser(body, allow_imports=True,
                      experimental_byte_views=DEFAULT_SOURCE_PROFILE is SourceProfile.READONLY_BYTES)
    fragment.block()
    fragment.take('<eof>')
    with edit_lock():
        data, info = read_source(path)
        graph, root = source_graph(path, data)
        if source_revision(graph, root) != expected:
            raise EditError('E_STALE', 'source changed; inspect it again before editing')
        source = data.decode('utf-8')
        start, end = body_span(source, entry)
        updated = (source[:start] + body + source[end:]).encode('utf-8')
        new_graph = Graph(path, source=updated.decode('utf-8'))
        new_root = new_graph.read(new_graph.entry, Token('', 1, 1, new_graph.entry.name))
        new_graph.check(new_root)
        new_revision = source_revision(new_graph, new_root)
        def verify():
            current, current_info = read_source(path)
            if current != data or (current_info.st_dev, current_info.st_ino, current_info.st_mtime_ns) != (
                    info.st_dev, info.st_ino, info.st_mtime_ns) or not graph.unchanged() or not new_graph.unchanged():
                raise EditError('E_STALE', 'source changed during validation; edit not published')
        durability = publish(path, updated, info, verify)
        return dict(status='applied', revision=new_revision, validation='surface-check-passed',
                    core_admission='not-run', **durability, **revision_scope(new_root))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['inspect', 'apply'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', required=True)
    parser.add_argument('--expect', help='exact source or module-graph Git blob identity returned by inspect')
    parser.add_argument('--body-file', type=Path, help='UTF-8 file containing exactly one brace-delimited body')
    args = parser.parse_args(argv)
    try:
        if args.command == 'inspect':
            if args.expect or args.body_file:
                raise EditError('E_ARGUMENT', 'inspect does not accept edit arguments')
            result = inspect(args.source, args.entry)
        else:
            if not args.expect or not args.body_file:
                raise EditError('E_ARGUMENT', 'apply requires --expect and --body-file')
            with args.body_file.open('rb') as stream:
                body = stream.read(65537).decode('utf-8')
            result = apply(args.source, args.entry, args.expect, body)
        print(json.dumps(encode(result), separators=(',', ':')))
        return 0
    except Diagnostic as error:
        print(json.dumps({'status':'rejected', 'diagnostic':error.record()}), file=sys.stderr)
    except EditError as error:
        print(json.dumps({'status':'rejected', 'code':error.code, 'message':str(error)}), file=sys.stderr)
    except (OSError, UnicodeError, subprocess.SubprocessError) as error:
        print(json.dumps({'status':'tool-error', 'message':str(error)}), file=sys.stderr)
    return 2


if __name__ == '__main__':
    raise SystemExit(main())
