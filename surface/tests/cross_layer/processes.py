"""Bound owned test subprocess groups and preserve timeout diagnostics."""
import os
import signal
import subprocess


def run_process(argv, *, cwd=None, stdin=None, timeout=180, env=None):
    args = list(map(str, argv))
    with subprocess.Popen(args, cwd=cwd, env=env, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True, start_new_session=True) as process:
        try:
            stdout, stderr = process.communicate(stdin, timeout=timeout)
        except BaseException as error:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = process.communicate()
            if isinstance(error, subprocess.TimeoutExpired):
                raise subprocess.TimeoutExpired(args, timeout, output=stdout, stderr=stderr) from None
            raise
        return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)
