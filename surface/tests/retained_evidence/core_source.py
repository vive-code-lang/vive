"""Compare declarations in captured Core programs with maintained inputs.

Byte and token measurements use the original captured text.
"""
from functools import cache
import re
import subprocess


@cache
def frozen(revision, path):
    """Read a fixture as it stood when the original observations were recorded."""
    return subprocess.check_output(['git', 'show', f'{revision}:./{path.name}'],
                                   cwd=path.parent, text=True)


def declarations(source):
    directive = 'import storage\n'
    if source.startswith(directive):
        return source.removeprefix(directive).removeprefix('\n')
    return source.replace('\n' + directive, '\n')


def for_replay(source):
    """Keep captured line numbers when executing an archived fixture."""
    return ''.join(line.removeprefix('import storage') if line.rstrip('\r\n') == 'import storage' else line
                   for line in source.splitlines(keepends=True))


def matches_fixture(path, captured):
    current = path.read_bytes()
    return current == captured or (path.suffix == '.vive' and current == declarations(captured.decode()).encode())


def admitted(receipt, *, count=None):
    match = re.fullmatch(r'checked ([1-9][0-9]*) (?:typed )?procedures\n', receipt)
    return match is not None and (count is None or int(match[1]) == count)
