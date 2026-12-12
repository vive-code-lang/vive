# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure live LSP diagnostic publication, not parsing or frontend invocation counts."""
from contextlib import ExitStack, contextmanager
import argparse
import hashlib
import json
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
TOOLING = ROOT / 'core/tests/integration/tooling'
sys.path.insert(0, str(TOOLING))
from lsp import at, message, replies


def span(line, start, end):
    return dict(start=at(line, start), end=at(line, end))


ERROR = dict(code='S_NAME', source='vive', severity=1, message='unbound name x', range=span(2, 32, 33))
EDIT = span(2, 32, 33)
SEED = ROOT / 'surface/tests/named-exports/left.vive'
PEERS = 8
PAIRS = 12


class Session:
    def __init__(self, proc):
        self.proc = proc
        self.stream = replies(proc.stdout)
        self.serial = 0

    def exchange(self, method, params, *, notification=b''):
        self.serial += 1
        packet = notification + message(method, params, self.serial)
        notices = {}
        start = perf_counter_ns()
        self.proc.stdin.write(packet)
        self.proc.stdin.flush()
        for row in self.stream:
            if 'id' in row:
                elapsed = perf_counter_ns() - start
                assert row['id'] == self.serial, row
                return notices, row, elapsed
            assert row['method'] == 'textDocument/publishDiagnostics', row
            diag = row['params']
            assert diag['uri'] not in notices, diag
            notices[diag['uri']] = diag
        raise RuntimeError('LSP closed before response')

    def update(self, name, params, barrier):
        notices, row, elapsed = self.exchange('textDocument/documentSymbol', {'textDocument': {'uri': barrier}},
                                              notification=message('textDocument/' + name, params))
        assert isinstance(row['result'], list), row
        return notices, elapsed

    def open(self, path, text, version=1):
        uri = path.as_uri()
        return self.update('didOpen', dict(textDocument=dict(uri=uri, text=text, version=version, languageId='vive')), uri)[0]


@contextmanager
def session(cmd):
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            s = Session(proc)
            _, init, _ = s.exchange('initialize', {'capabilities': {}})
            assert init['result']['capabilities']['positionEncoding'] == 'utf-16'
            proc.stdin.write(message('initialized', {}))
            yield s
            _, end, _ = s.exchange('shutdown', None)
            assert end['result'] is None
            proc.stdin.write(message('exit'))
            proc.stdin.close()
            assert proc.wait(timeout=5) == 0
        finally:
            if proc.poll() is None:
                proc.kill()


def published(uri, version, bad):
    return dict(uri=uri, version=version, diagnostics=[ERROR] if bad else [])


def missing_dependency(s, root):
    middle = root / 'middle.vive'
    dep = root / 'arithmetic.vive'
    middle.write_bytes((TOOLING / middle.name).read_bytes())
    original = s.open(middle, middle.read_text())[middle.as_uri()]
    err, = original['diagnostics']
    assert original['version'] == 1 and err['code'] == 'S_IMPORT' and 'arithmetic.vive' in err['message'], original
    assert err['range'] == span(1, 7, 17), original
    # No import graph was successfully loaded. Opening the missing buffer (never on disk)
    # must nevertheless clear the diagnostic at its unchanged importer version.
    added = s.open(dep, (TOOLING / dep.name).read_text())
    assert added == {p.as_uri(): published(p.as_uri(), 1, False) for p in [middle, dep]}, added
    closed, _ = s.update('didClose', {'textDocument': {'uri': dep.as_uri()}}, middle.as_uri())
    assert closed[middle.as_uri()] == original and not dep.exists(), closed


def measure(cmd, root):
    text = SEED.read_text()
    bad = text.replace('return n + 1;', 'return x + 1;')
    assert len(text) == len(bad) and text.splitlines()[2][32:33] == 'n' and bad.splitlines()[2][32:33] == 'x'
    target = root / 'left.vive'
    target.write_text(text)
    uri = target.as_uri()
    siblings = [root / f'peer{i}.vive' for i in range(PEERS)]
    for p in siblings:
        p.write_text(text.replace('named.left', p.stem))
    samples = []
    with session(cmd) as control:
        missing_dependency(control, root)
    # Independent fresh opens, outside the clock: current full text, not incremental edits.
    fresh = {}
    for state in (False, True):
        with session(cmd) as control:
            report = control.open(target, bad if state else text)[uri]
            assert report == published(uri, 1, state), report
            fresh[state] = report['diagnostics']
    with ExitStack() as stack:
        servers = {}
        for arm in ('healthy', 'broken'):
            s = servers[arm] = stack.enter_context(session(cmd))
            for p in siblings:
                other = (text if arm == 'healthy' else bad).replace('named.left', p.stem)
                assert s.open(p, other)[p.as_uri()] == published(p.as_uri(), 1, arm == 'broken')
            assert s.open(target, text)[uri] == published(uri, 1, False)
        for pair in range(-1, PAIRS):  # warm-up edits; fresh server startup is not an edit
            for failed in (True, False):
                version = 2 * (pair + 1) + (2 if failed else 3)
                change = dict(textDocument=dict(uri=uri, version=version),
                              contentChanges=[dict(range=EDIT, text='x' if failed else 'n')])
                for arm in (('healthy', 'broken') if pair % 2 == 0 else ('broken', 'healthy')):
                    s = servers[arm]
                    reports, wall = s.update('didChange', change, uri)
                    want = {uri: dict(uri=uri, version=version, diagnostics=fresh[failed])}
                    want.update((p.as_uri(), published(p.as_uri(), 1, arm == 'broken')) for p in siblings)
                    # Unchanged peers may be safely left unpublished. Measure that choice;
                    # do not require the server to repeat redundant notifications.
                    assert uri in reports and all(row == want[key] for key, row in reports.items()), (arm, version, reports)
                    if pair >= 0:
                        samples.append(dict(pair=pair, state='failed' if failed else 'repaired', peers=arm,
                                            wallNs=wall, publications=len(reports)))
                    if pair == 0:
                        edit = dict(textDocument=dict(uri=uri, version=version-1), entry='left', text='{ return n; }')
                        _, result, _ = s.exchange('vive/checkBodyEdit', edit)
                        assert result['error']['code'] == -32602 and 'source version changed' in result['error']['message']
                        if not failed:
                            current = dict(uri=uri, version=version)
                            _, accepted, _ = s.exchange('vive/checkBodyEdit', {**edit, 'textDocument': current})
                            change_set, = accepted['result']['documentChanges']
                            assert change_set['textDocument'] == current and change_set['edits']
        assert target.read_text() == text and all(p.read_text() == text.replace('named.left', p.stem) for p in siblings)
    return samples


def summary(samples):
    result = {}
    for state in ('failed', 'repaired'):
        arms = {arm: [r['wallNs'] for r in samples if r['state'] == state and r['peers'] == arm]
                for arm in ('healthy', 'broken')}
        ratios = sorted(b/a for a, b in zip(arms['healthy'], arms['broken'], strict=True))
        result[state] = dict(medianMs={k: statistics.median(v)/1e6 for k, v in arms.items()},
                             pairedRatio=statistics.median(ratios), band=[ratios[2], ratios[-3]])
    return result


def timeout(*_):
    raise TimeoutError('LSP session exceeded its deadline')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path, help='native compiler from the Linux Vive wheel (invoked with lsp)')
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    cmd = args.compiler.resolve(strict=True)
    with cmd.open('rb') as f:
        assert f.read(4) == b'\x7fELF', 'expected native Linux compiler'
        f.seek(0)
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(90)
    with tempfile.TemporaryDirectory(prefix='vive-refresh-') as tmp:
        samples = measure([cmd, 'lsp'], Path(tmp).resolve())
    signal.alarm(0)
    print(json.dumps(dict(compilerSha256=digest, siblings=PEERS, pairs=PAIRS, summary=summary(samples), samples=samples)))


if __name__ == '__main__':
    main()
