"""Linux-only owned groups: drain on workers, observe/reap only on caller."""
from concurrent.futures import ThreadPoolExecutor
import os
import signal
import subprocess
import sys
import time


class _Deadline(TimeoutError):
    pass


def _drain(pipe, chunks):
    while chunk := pipe.read(65536):
        chunks.append(chunk)


def _feed(pipe, value):
    try:
        if value is not None:
            pipe.write(value)
            pipe.flush()
    except BrokenPipeError:
        pass
    finally:
        try:
            pipe.close()
        except BrokenPipeError:
            pass


def run_process(argv, *, cwd=None, stdin=None, timeout=180, env=None, binary=False):
    """Require Linux WNOWAIT/default SIGCHLD and no external child reaper.

    IO threads never reap. A leader remains unreaped until group cleanup has
    finished or success is irrevocably in the no-further-signalling phase.
    binary=True preserves wire bytes; text uses Popen's normal translation.
    """
    if (sys.platform != 'linux' or not callable(getattr(os, 'waitid', None))
            or not all(type(getattr(os, key, None)) is int for key in
                       ('P_PID', 'WEXITED', 'WNOHANG', 'WNOWAIT'))
            or signal.getsignal(signal.SIGCHLD) != signal.SIG_DFL):
        raise RuntimeError('Linux WNOWAIT and default SIGCHLD required before launch')
    args = list(map(str, argv))
    chunks = ([], [])
    workers, futures, error, reaping = None, [], None, False
    cleanup_errors = []
    deadline = None if timeout is None else time.monotonic() + timeout
    process = None
    try:
        process = subprocess.Popen(args, cwd=cwd, env=env, stdin=subprocess.PIPE,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   text=not binary, start_new_session=True)
        workers = ThreadPoolExecutor(max_workers=3)
        futures = [workers.submit(_feed, process.stdin, stdin),
                   workers.submit(_drain, process.stdout, chunks[0]),
                   workers.submit(_drain, process.stderr, chunks[1])]
        while True:
            complete = all(future.done() for future in futures)
            for future in futures:
                if future.done():
                    future.result()
            try:
                exited = os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
            except ChildProcessError:
                reaping = True  # A foreign reaper invalidated the group-ID pin.
                raise RuntimeError('owned child was reaped outside this helper') from None
            if exited is not None and complete:
                break
            remaining = None if deadline is None else deadline - time.monotonic()
            if remaining is not None and remaining <= 0:
                raise _Deadline()
            time.sleep(0.01 if remaining is None else min(0.01, remaining))
        reaping = True
        process.wait()
    except BaseException as caught:
        error = caught
        if process is not None and not reaping:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except BaseException as cleanup:
                cleanup_errors.append(cleanup)
        reaping = True
        if process is not None:
            try:
                process.wait()
            except BaseException as cleanup:
                cleanup_errors.append(cleanup)
    finally:
        if workers is not None:
            try:
                workers.shutdown(wait=True)
            except BaseException as cleanup:
                if error is None:
                    error = cleanup
                else:
                    cleanup_errors.append(cleanup)
        for pipe in (() if process is None else (process.stdin, process.stdout, process.stderr)):
            try:
                pipe.close()
            except BrokenPipeError:
                pass
            except BaseException as cleanup:
                if error is None:
                    error = cleanup
                else:
                    cleanup_errors.append(cleanup)
    empty = b'' if binary else ''
    stdout, stderr = (empty.join(part) for part in chunks)
    if error is not None:
        if isinstance(error, _Deadline):
            error = subprocess.TimeoutExpired(args, timeout, output=stdout, stderr=stderr)
        else:
            error.stdout, error.stderr = stdout, stderr
        if cleanup_errors:
            error.process_cleanup_errors = cleanup_errors
        raise error
    return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)
