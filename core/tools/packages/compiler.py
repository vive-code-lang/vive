"""Run the Core and native compilers with deterministic diagnostics."""
from contextlib import contextmanager
import json
import os
from queue import Empty, LifoQueue
import subprocess

from .manifest import encode


def execute(argv, *, stdin=None, stdout=None, env=None):
    run = subprocess.run(argv, stdin=stdin, stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE,
                         env=env, text=True)
    if run.returncode:
        raise ValueError(run.stderr.strip() or (run.stdout or "").strip() or f"{argv[0]} failed")


@contextmanager
def package_compiler(binary):
    """Keep sequential requests on one warm heap. Overlapping requests get separate workers."""
    idle = LifoQueue()

    def invoke(mode, source, output, tables=None):
        try:
            worker = idle.get_nowait()
        except Empty:
            # A Lean panic can return a default value. Never cache that result.
            worker = subprocess.Popen([binary, "serve"], stdin=subprocess.PIPE,
                                      stdout=subprocess.PIPE, text=True, encoding="utf-8",
                                      env={**os.environ, "LEAN_ABORT_ON_PANIC": "1"})

        def exchange(request):
            worker.stdin.write(json.dumps(request) + "\n")
            worker.stdin.flush()
            reply = worker.stdout.readline()
            if not reply:
                raise ValueError(f"{binary} exited during {mode} with status {worker.wait()}")
            return json.loads(reply)

        try:
            reply = exchange(["admit-tables" if tables else mode, str(source), str(output)])
            if tables and isinstance(reply, list):
                reply = exchange(tables(reply))
        except BaseException:
            with worker:
                worker.kill()
            raise
        idle.put(worker)
        if reply is not None:
            raise ValueError(reply)

    try:
        yield invoke
    finally:
        while True:
            try:
                worker = idle.get_nowait()
            except Empty:
                break
            with worker:
                worker.stdin.close()


def write(path, data):
    path.write_text(encode(data))
    return str(path)


