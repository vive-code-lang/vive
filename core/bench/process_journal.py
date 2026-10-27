"""Record native build and benchmark commands, process times, and complete output."""
import json
import os
import subprocess
import time


def logged(journal, argv, **meta):
    argv = list(map(str, argv))
    start = time.time_ns()
    child = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    affinity = sorted(os.sched_getaffinity(child.pid))
    stdout, stderr = child.communicate()
    print(json.dumps(dict(argv=argv, pid=child.pid, affinity=affinity, start_ns=start,
                          end_ns=time.time_ns(), status=child.returncode, stdout=stdout,
                          stderr=stderr, **meta)), file=journal, flush=True)
    if child.returncode:
        raise RuntimeError((argv, stdout[-500:], stderr))
    return stdout
