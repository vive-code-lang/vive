"""Frozen child literal; source-only plan, not executed."""
import os
import signal

signal.signal(signal.SIGALRM, signal.SIG_DFL)
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
signal.alarm(8)
os.write(1, b'status65\r\n')
os.write(2, b'ordinary-status65\n')
raise SystemExit(65)
