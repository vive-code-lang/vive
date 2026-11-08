"""Replay the producer's final guard, changing only the two selected artifact reads."""
from collections import Counter
from copy import deepcopy
import os
from pathlib import Path
import stat
import sys
import tempfile
from time import perf_counter_ns

from inputs import HEAD, controller, read_json, require


def live_identity(code, path):
    require(path == path.resolve(strict=True), 'redirected snapshot source: ' + str(path))
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        info = os.fstat(fd)
        identity = code.identity(info)
        require(stat.S_ISREG(info.st_mode) and code.identity(path.lstat()) == identity,
                'snapshot source changed during observation')
        return identity
    finally:
        os.close(fd)


class Guard:
    def __init__(self, state, mode):
        self.state = state
        self.inputs = read_json(state/'inputs.json')
        self.repo = Path(self.inputs['checkout'])
        self.code = code = controller(self.repo)
        code.ROOT = self.repo
        code.CASE_ROOT = state/'case'
        code.INSTALLED = Path(self.inputs['installed'])
        c = self.c = object.__new__(code.Controller)
        self.report_directory = tempfile.TemporaryDirectory(prefix='guard-report-', dir=state)
        c.root, c.head, c.out = self.repo, HEAD, Path(self.report_directory.name)
        self.original_report = read_json(state/'baseline-report.json')
        self.original_read = code.inspect_file
        self.snapshots = {}
        self.enrollment_ns = {}
        c.protected = {}
        for name, expected in self.inputs['protected'].items():
            path = Path(name)
            c.protected[path] = self.original_read(path)[0]
            code.exact(c.protected[path], expected)
        c.external = {}
        for key, row in self.inputs['external'].items():
            path = Path(row['path'])
            retain = mode == 'snapshot' and key != 'interpreter'
            start = perf_counter_ns()
            observed, data = self.original_read(path, retain=retain)
            self.enrollment_ns[key] = perf_counter_ns() - start
            code.exact(observed, row)
            c.external[path] = observed
            if retain:
                self.snapshots[path] = (observed, data)
        python = Path(self.inputs['external']['interpreter']['path'])
        logical = Path(self.inputs['python_link'])
        c.runtime = dict(interpreter=dict(canonical=str(python)))
        c.interpreter_link = logical, code.identity(logical.lstat())
        c.controller_python = code.running_python_association(sys.executable, python)
        c.namespace_before = c.namespace()
        c.installation_before = code.tree_stamp(code.INSTALLED)
        c.case_before = code.case_stamp()
        self.original_git = c.git
        c.git = self._git
        code.inspect_file = self._read
        self.observe_files = False

    def _read(self, path, *, retain=False):
        if path in self.snapshots:
            expected, data = self.snapshots[path]
            identity = live_identity(self.code, path)
            result = dict(bytes=identity[2], blob=expected['blob'], identity=identity), data if retain else None
            count = 0
        else:
            result = self.original_read(path, retain=retain)
            count = result[0]['bytes']
        if self.observe_files:
            self.read_calls[str(path)] += 1
            self.read_bytes[str(path)] += count
        return result

    def _git(self, *args):
        start = perf_counter_ns()
        result = self.original_git(*args)
        self.git_calls.append(dict(argv=['/usr/bin/git', *args], ns=perf_counter_ns()-start,
                                   stdout=result.decode()))
        return result

    def run(self, observe_files=False):
        self.observe_files = observe_files
        self.read_calls, self.read_bytes = Counter(), Counter()
        self.git_calls = []
        self.c.report = deepcopy(self.original_report)
        self.c.save()
        start = perf_counter_ns()
        try:
            self.c.guard('isolated-final')
        finally:
            self.elapsed_ns = perf_counter_ns() - start

    def terminal(self):
        start = perf_counter_ns()
        for key in ('artifact', 'build_record'):
            row = self.inputs['external'][key]
            path = Path(row['path'])
            require(self.original_read(path)[0] == self.c.external[path], 'changed terminal artifact: ' + key)
        return perf_counter_ns() - start
