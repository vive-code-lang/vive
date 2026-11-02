"""Retain every child command and both streams, including unsuccessful children."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import signal
import subprocess
import time

COUNTERS = {}


def utc():
    return datetime.now(timezone.utc).isoformat()


def stop(child, timeout):
    # This session contains only the command and its descendants. SIGINT lets
    # a Python phase unwind its nested journal before the bounded kill fallback.
    try:
        os.killpg(child.pid, signal.SIGINT)
    except ProcessLookupError:
        pass
    try:
        child.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()
    # A command may exit before its descendants. Cancel that owned remainder.
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def stream(path):
    return path.read_text(errors="replace") if path.exists() else ""


def run(journal, argv, cwd=None, env=None, stop_timeout=5):
    journal = Path(journal)
    argv = list(map(str, argv))
    cwd = str(Path(cwd or Path.cwd()).resolve())
    streams = journal.parent / "streams"
    streams.mkdir(exist_ok=True)
    if journal not in COUNTERS:
        COUNTERS[journal] = len(list(streams.glob("*.stdout")))
    number = COUNTERS[journal]
    COUNTERS[journal] += 1
    stdin = streams / f"{number:06d}.stdin"
    stdout = streams / f"{number:06d}.stdout"
    stderr = streams / f"{number:06d}.stderr"
    stdin.touch(exist_ok=False)
    start = utc()
    monotonic_start = time.monotonic_ns()
    child = None
    selected = env if env is not None else os.environ
    common = dict(argv=argv, cwd=cwd, start_utc=start, stdin_file=str(stdin),
                  monotonic_start_ns=monotonic_start,
                  stdout_file=str(stdout), stderr_file=str(stderr),
                  cpu_mask=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
                  selected_environment={k: selected[k] for k in
                                        ("CC", "CXX", "RUSTC", "PYTHONPATH", "ASAN_OPTIONS", "UBSAN_OPTIONS") if k in selected})
    try:
        with stdin.open("r") as inp, stdout.open("x") as out, stderr.open("x") as err:
            child = subprocess.Popen(argv, cwd=cwd, env=env, text=True, stdin=inp, stdout=out, stderr=err,
                                     start_new_session=True)
            common.update(pid=child.pid, owned_process_group=child.pid)
            with journal.open("a") as f:
                f.write(json.dumps(dict(common, event="start")) + "\n")
            code = child.wait()
            end, monotonic_end = utc(), time.monotonic_ns()
        p = subprocess.CompletedProcess(argv, code, stream(stdout), stream(stderr))
        row = dict(common, event="exit", end_utc=end, monotonic_end_ns=monotonic_end,
                   exit=p.returncode, stdout=p.stdout, stderr=p.stderr)
    except BaseException as error:
        try:
            if child is not None:
                stop(child, stop_timeout)
        finally:
            row = dict(common, event="exception", end_utc=utc(), monotonic_end_ns=time.monotonic_ns(),
                       exit=child.returncode if child is not None else None,
                       exception=dict(type=type(error).__name__, message=str(error)),
                       stdout=stream(stdout), stderr=stream(stderr))
            with journal.open("a") as f:
                f.write(json.dumps(row) + "\n")
        raise
    with journal.open("a") as f:
        f.write(json.dumps(row) + "\n")
    if p.returncode:
        raise subprocess.CalledProcessError(p.returncode, argv, p.stdout, p.stderr)
    return p
