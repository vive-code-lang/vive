"""Bound owned subprocess groups and preserve timeout/interruption diagnostics."""
from concurrent.futures import ThreadPoolExecutor
import os
import signal
import subprocess


def run_process(argv, *, cwd=None, stdin=None, timeout=180, env=None, binary=False):
    """Use binary=True when physical wire bytes must survive without translation."""
    args = list(map(str, argv))
    with subprocess.Popen(args, cwd=cwd, env=env, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=not binary, start_new_session=True) as process:
        # Python delivers signals on the main thread. Drain the pipes on a
        # worker so an interrupt cannot discard bytes between read and append.
        with ThreadPoolExecutor() as reader:
            streams = reader.submit(process.communicate, stdin)
            try:
                stdout, stderr = streams.result(timeout)
            except BaseException as error:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                stdout, stderr = streams.result()
                if isinstance(error, TimeoutError):
                    raise subprocess.TimeoutExpired(args, timeout, output=stdout, stderr=stderr) from None
                error.stdout = stdout
                error.stderr = stderr
                raise
        return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)
