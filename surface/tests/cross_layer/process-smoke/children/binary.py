"""Frozen child literal; source-only plan, not executed."""
import os
import signal
import sys

signal.signal(signal.SIGALRM, signal.SIG_DFL)
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
signal.alarm(8)
data = sys.stdin.buffer.read()
os.write(1, b'wire:\x00\xff\r\n' + data)
os.write(2, b'err:\xfe\x00\r\n')
