"""Exec an approved query fd while its single-threaded creator is alive."""
import ctypes
import os
import signal
import sys

# Linux prctl(2), PR_SET_PDEATHSIG. All variadic arguments have word width.
def arm(expected_parent):
    libc = ctypes.CDLL(None, use_errno=True)
    prctl = libc.prctl
    prctl.argtypes = (ctypes.c_int, ctypes.c_ulong, ctypes.c_ulong,
                      ctypes.c_ulong, ctypes.c_ulong)
    prctl.restype = ctypes.c_int
    if prctl(1, signal.SIGKILL, 0, 0, 0) == -1:
        number = ctypes.get_errno()
        raise OSError(number, os.strerror(number))
    if os.getppid() != expected_parent:
        os.write(2, b'query: parent changed\n')
        os._exit(75)


def exec_query(fd, provider):
    os.execve(fd, ['declarations', '--snapshot', provider], {'LC_ALL': 'C', 'TZ': 'UTC'})


if __name__ == '__main__':
    arm(int(sys.argv[1]))
    exec_query(int(sys.argv[2]), sys.argv[3])
