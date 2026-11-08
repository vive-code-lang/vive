"""Private authored-location input; it grants no custody or edit authority."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import stat

MAX_BYTES = 1024
_KEYS = {'function', 'function_span', 'statement', 'head_span'}


class SelectionError(ValueError):
    """A bounded selector could not be read or parsed; safe for CLI reporting."""


def _span(value):
    return (type(value) is tuple and len(value) == 4
            and all(type(part) is int and part >= 1 for part in value)
            and value[0] == value[2] and value[1] < value[3])


@dataclass(frozen=True, slots=True)
class Selection:
    function: int
    function_span: tuple[int, int, int, int]
    statement: int
    head_span: tuple[int, int, int, int]

    def __post_init__(self):
        if (type(self.function) is not int or self.function < 0
                or type(self.statement) is not int or self.statement < 0
                or not _span(self.function_span) or not _span(self.head_span)):
            raise SelectionError('custody selection requires nonnegative integer ordinals and same-line spans')

    def as_json(self):
        """Return fresh containers without exposing mutable owned state."""
        return dict(function=self.function, function_span=list(self.function_span),
                    statement=self.statement, head_span=list(self.head_span))


def _pairs(rows):
    result = {}
    for key, value in rows:
        if key in result:
            raise SelectionError('custody selection has duplicate JSON keys')
        result[key] = value
    return result


def _number(_):
    raise SelectionError('custody selection requires integer JSON numbers')


def parse_selection(raw):
    """Parse one complete UTF-8 value, with the byte cap before decoding."""
    if type(raw) is not bytes:
        raise SelectionError('custody selection input must be bytes')
    if len(raw) > MAX_BYTES:
        raise SelectionError('custody selection exceeds 1024 bytes')
    try:
        value = json.loads(raw.decode('utf-8'), object_pairs_hook=_pairs,
                           parse_float=_number, parse_constant=_number)
    except SelectionError:
        raise
    except (UnicodeError, ValueError, RecursionError) as error:
        raise SelectionError('custody selection must be valid UTF-8 JSON') from error
    if (type(value) is not dict or set(value) != _KEYS
            or type(value['function_span']) is not list or type(value['head_span']) is not list):
        raise SelectionError('custody selection requires exactly function, function_span, statement and head_span')
    return Selection(value['function'], tuple(value['function_span']),
                     value['statement'], tuple(value['head_span']))


def _identity(info):
    return (info.st_dev, info.st_ino, info.st_mode, info.st_nlink, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def read_selection(path):
    """Freeze one bounded read; reject observed identity/metadata changes.

    This is a location hint, not an atomic byte snapshot or freshness proof.
    Concurrent writes with unchanged observed stat fields may go undetected.
    """
    try:
        path = Path(path)
        before = path.lstat()
        if not stat.S_ISREG(before.st_mode):
            raise SelectionError('custody selection must be a regular file')
        if before.st_size > MAX_BYTES:
            raise SelectionError('custody selection exceeds 1024 bytes')
        flags = os.O_RDONLY | getattr(os, 'O_CLOEXEC', 0) | getattr(os, 'O_NOFOLLOW', 0) | getattr(os, 'O_NONBLOCK', 0)
        fd = os.open(path, flags)
        try:
            opened = os.fstat(fd)
            if _identity(opened) != _identity(before):
                raise SelectionError('custody selection changed during read')
            raw = os.read(fd, MAX_BYTES+1)
            after, current = os.fstat(fd), path.lstat()
            if (len(raw) != before.st_size or _identity(after) != _identity(before)
                    or _identity(current) != _identity(before)):
                raise SelectionError('custody selection changed during read')
        finally:
            os.close(fd)
    except SelectionError:
        raise
    except (OSError, ValueError, TypeError) as error:
        raise SelectionError('cannot read custody selection') from error
    return parse_selection(raw)
