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
from surface.compiler.frontend import Checked, Diagnostic, Parser, PROFILE


class EditError(Exception):
    def __init__(self, code, message):
        self.code = code
        super().__init__(message)


def revision(data):
    """Use Git's ordinary blob identity, without writing an object or a commit."""
    return subprocess.check_output(['git', 'hash-object', '--no-filters', '--stdin'],
                                   input=data, cwd=ROOT).decode().strip()


def read_source(path):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise EditError('E_FILE', 'source must be a regular file with one hard link')
    with path.open('rb') as stream:
        data = stream.read(65537)
    if len(data) > 65536:
        raise EditError('E_LIMIT', 'source exceeds 64 KiB')
    return data, info


def body_span(source, entry):
    parser = Parser(source)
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
    lines = [0, *[i+1 for i, char in enumerate(source) if char == '\n']]
    def offset(token):
        return lines[token.line-1] + token.column-1
    return offset(parser.tokens[opening]), offset(parser.tokens[closing])+1


def inspect(path, entry):
    data, _ = read_source(path)
    source = data.decode('utf-8')
    start, end = body_span(source, entry)
    result = dict(profile=PROFILE, entry=entry, revision=revision(data), body=source[start:end],
                  core_admission='not-run')
    try:
        Checked(source)
        result['validation'] = 'surface-check-passed'
    except Diagnostic as error:
        result.update(validation='surface-check-failed', diagnostic=error.record())
    return result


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


def apply(path, entry, expected, body):
    # Parsing one block to EOF prevents injecting sibling declarations.
    fragment = Parser(body)
    fragment.block()
    fragment.take('<eof>')
    with edit_lock():
        data, info = read_source(path)
        if revision(data) != expected:
            raise EditError('E_STALE', 'source changed; inspect it again before editing')
        source = data.decode('utf-8')
        start, end = body_span(source, entry)
        updated = (source[:start] + body + source[end:]).encode('utf-8')
        Checked(updated.decode('utf-8'))
        new_revision = revision(updated)
        fd, temporary = tempfile.mkstemp(prefix='.' + path.name + '.edit-', dir=path.parent)
        try:
            with os.fdopen(fd, 'wb') as stream:
                os.fchmod(stream.fileno(), stat.S_IMODE(info.st_mode))
                stream.write(updated)
                stream.flush()
                os.fsync(stream.fileno())
            current, current_info = read_source(path)
            if current != data or (current_info.st_dev, current_info.st_ino, current_info.st_mtime_ns) != (
                    info.st_dev, info.st_ino, info.st_mtime_ns):
                raise EditError('E_STALE', 'source changed during validation; edit not published')
            os.replace(temporary, path)
            # A failed directory fsync means publication happened but durability is uncertain.
            try:
                directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    os.fsync(directory)
                finally:
                    os.close(directory)
            except OSError as error:
                return dict(status='applied', revision=new_revision, validation='surface-check-passed',
                            core_admission='not-run', durability='unconfirmed', warning=str(error))
        finally:
            if os.path.exists(temporary):
                os.unlink(temporary)
        return dict(status='applied', revision=new_revision, validation='surface-check-passed',
                    core_admission='not-run', durability='fsync-completed')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['inspect', 'apply'])
    parser.add_argument('source', type=Path)
    parser.add_argument('--entry', required=True)
    parser.add_argument('--expect', help='exact source Git blob identity returned by inspect')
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
        print(json.dumps(result, separators=(',', ':')))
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
