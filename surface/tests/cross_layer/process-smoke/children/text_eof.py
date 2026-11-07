"""Frozen child literal; source-only plan, not executed."""
import os
import signal
import sys

signal.signal(signal.SIGALRM, signal.SIG_DFL)
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
signal.alarm(8)
data = sys.stdin.buffer.read()
if data:
    raise SystemExit(2)
os.write(1, 'α\r\nβ\rγ\n'.encode('utf-8'))
os.write(2, 'é\r\n'.encode('utf-8'))
