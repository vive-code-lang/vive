"""Machine interface to the shared, native Surface frontend."""
import atexit
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
from threading import Lock

from .native_driver import COMPILER, CORE, INSTALLED

BINARY = COMPILER if INSTALLED else CORE / '.lake/build/bin/surfaceCompiler'


@dataclass(frozen=True)
class Site:
    text: str
    line: int
    column: int
    source: str | None = None


class Diagnostic(Exception):
    def __init__(self, record, token=''):
        self.code = record['code']
        self.message = record['message']
        self.token = Site(token, record.get('line', 1),
                          record.get('column', 1), record.get('source'))
        self._record = record
        super().__init__(f'{self.token.line}:{self.token.column}: {self.code}: {self.message}')

    def record(self):
        return self._record.copy()


class Frontend:
    """One ordered JSON-lines stream per process. Each request supplies its own inputs."""

    def __init__(self, *, env=None):
        self.process = None
        self.env = env
        self.pid = os.getpid()
        self.lock = Lock()

    def close(self):
        if self.process is not None and self.pid == os.getpid():
            process, self.process = self.process, None
            try:
                process.stdin.close()
            except BrokenPipeError:
                pass
            process.wait()
            process.stdout.close()

    def request(self, operation, **fields):
        # A forked worker owns its own request stream, not the parent's pipe.
        if self.pid != os.getpid():
            self.process = None
            self.pid = os.getpid()
            self.lock = Lock()
        data = json.dumps(dict(operation=operation, **fields), ensure_ascii=False, default=os.fspath)
        with self.lock:
            if self.process is None:
                args = [str(BINARY), 'surface', 'serve'] if INSTALLED else [str(BINARY), 'serve']
                self.process = subprocess.Popen(args, env=self.env, stdin=subprocess.PIPE,
                                                stdout=subprocess.PIPE, text=True, encoding='utf-8')
            try:
                self.process.stdin.write(data + '\n')
                self.process.stdin.flush()
                line = self.process.stdout.readline()
            except BrokenPipeError:
                self.close()
                raise RuntimeError('native Surface compiler closed its request stream') from None
            if not line:
                code = self.process.wait()
                self.close()
                raise RuntimeError(f'native Surface compiler exited with status {code}')
            response = json.loads(line)
        if 'result' in response:
            return response['result']
        error = response['error']
        if error['status'] == 'rejected':
            raise Diagnostic(error['diagnostic'], error.get('token', ''))
        raise RuntimeError(error['message'])


_default = Frontend()
atexit.register(_default.close)
request = _default.request


def entry_path(source, directory):
    """Resolve a command spelling in its caller's project, including bundled entries."""
    path = directory / source
    if str(source).startswith(('std.', 'std/')) and not path.is_file():
        return Path(request('entry-path', path=source, directory=directory))
    return path
