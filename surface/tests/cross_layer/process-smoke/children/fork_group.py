"""Frozen two-mode child literal; no helper/target imports or execution here."""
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
mode = sys.argv[2]
if mode not in ('live', 'exited'):
    raise SystemExit(2)


def write(name, raw):
    fd = os.open(directory / name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC, 0o600)
    with os.fdopen(fd, 'wb') as stream:
        stream.write(raw)


def metadata(name):
    value = dict(pid=os.getpid(), ppid=os.getppid(), pgrp=os.getpgrp())
    write(name, (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode())


metadata('leader.json')
descendant = os.fork()
if descendant == 0:
    signal.alarm(8)
    metadata('descendant.json')
    os.write(2, b'descendant-ready\n')
    write('descendant-ready', b'ready\n')
    time.sleep(8)
    os._exit(0)

while not (directory / 'descendant-ready').exists():
    time.sleep(0.005)
if mode == 'exited':
    os.write(1, b'leader-exit\n')
    os._exit(0)
os.write(1, b'leader-live\n')
time.sleep(8)
os._exit(0)
