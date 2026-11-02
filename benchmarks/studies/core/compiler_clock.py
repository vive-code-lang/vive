"""Time one real Linux compiler process, including launch and wait4 resource use."""
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryFile
import time


def measure(argv, *, cpu, cwd=None, capture=False, output=None, env=None):
    """Return process clocks and status. Optionally retain stdout in memory or at a path."""
    command = list(map(str, argv))
    original = os.sched_getaffinity(0)
    with ExitStack() as stack:
        stderr = stack.enter_context(TemporaryFile())
        if output is not None:
            stdout = stack.enter_context(Path(output).open('wb'))
        elif capture:
            stdout = stack.enter_context(TemporaryFile())
        else:
            stdout = subprocess.DEVNULL
        os.sched_setaffinity(0, {cpu})
        try:
            utc_start = time.time_ns()
            start = time.perf_counter_ns()
            with subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr) as process:
                affinity = sorted(os.sched_getaffinity(process.pid))
                _, status, usage = os.wait4(process.pid, 0)
                end = time.perf_counter_ns()
                utc_end = time.time_ns()
                process.returncode = os.waitstatus_to_exitcode(status)
        finally:
            os.sched_setaffinity(0, original)
        stderr.seek(0)
        result = dict(pid=process.pid, argv=command, cpus=affinity, exit=process.returncode,
                      utc=[utc_start,utc_end], mono=[start,end], wall_ns=end-start,
                      user_ns=round(usage.ru_utime*1e9), system_ns=round(usage.ru_stime*1e9),
                      cpu_ns=round((usage.ru_utime+usage.ru_stime)*1e9), peak_kib=usage.ru_maxrss,
                      stderr=stderr.read().decode())
        if capture:
            if output is None:
                stdout.seek(0)
                result['stdout'] = stdout.read().decode()
            else:
                stdout.flush()
                result['stdout'] = Path(output).read_text()
        return result
