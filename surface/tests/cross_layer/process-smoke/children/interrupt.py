"""Frozen child literal; only the future caller signals its OWN runner PID."""
import json
import os
from pathlib import Path
import signal
import sys
import time

signal.signal(signal.SIGALRM, signal.SIG_DFL)
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
signal.alarm(8)
directory = Path(sys.argv[1])
value = dict(pid=os.getpid(), ppid=os.getppid(), pgrp=os.getpgrp())
fd = os.open(directory / 'leader.json', os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC, 0o600)
with os.fdopen(fd, 'wb') as stream:
    stream.write((json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode())
os.write(1, b'interrupt-ready\n')
os.write(2, b'interrupt-stderr\r\n')
fd = os.open(directory / 'interrupt-ready', os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC, 0o600)
with os.fdopen(fd, 'wb') as stream:
    stream.write(b'ready\n')
time.sleep(8)
os._exit(0)
