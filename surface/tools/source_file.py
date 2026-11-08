"""Read a selected regular file through the descriptor that was checked."""
from contextlib import contextmanager
import errno
import os
import stat


class NotRegularFile(OSError):
    pass


@contextmanager
def open_regular(path):
    flags = os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW
    try:
        fd = os.open(path, flags)
    except OSError as error:
        if error.errno == errno.ELOOP:
            raise NotRegularFile('source path is a symbolic link') from error
        raise
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise NotRegularFile('source must be a regular file')
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            yield stream, info
    finally:
        os.close(fd)
