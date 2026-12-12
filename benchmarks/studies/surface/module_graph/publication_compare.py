# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare two source-matched persistent LSPs on the same incremental edits."""
import argparse
from contextlib import ExitStack
import hashlib
import json
from pathlib import Path
import signal
from statistics import median
import tempfile

from diagnostic_refresh import EDIT, PAIRS, PEERS, SEED, missing_dependency, published, session, timeout


def edit(server, uri, version, broken):
    change = dict(textDocument=dict(uri=uri, version=version),
                  contentChanges=[dict(range=EDIT, text='x' if broken else 'n')])
    return server.update('didChange', change, uri)


def run(servers, paths, text, broken_peers, block):
    target, *peers = paths
    uri = target.as_uri()
    peer_reports = {p.as_uri(): published(p.as_uri(), 1, broken_peers) for p in peers}
    for server in servers.values():
        for p in peers:
            source = p.read_text()
            if broken_peers:
                source = source.replace('return n + 1', 'return x + 1')
            assert server.open(p, source)[p.as_uri()] == peer_reports[p.as_uri()]
        assert server.open(target, text)[uri] == published(uri, 1, False)
        # Equal diagnostics at a new target version still get delivered. A full
        # refresh retains the explicit snapshot for every open document.
        for version, broken in [(2, False), (3, True), (4, True), (5, False)]:
            reports, _ = edit(server, uri, version, broken)
            assert reports[uri] == published(uri, version, broken), reports
        saved, _ = server.update('didSave', {'textDocument': {'uri': uri}}, uri)
        assert saved == {**peer_reports, uri: published(uri, 5, False)}, saved
    rows = []
    for pair in range(-1, PAIRS):
        order = list(servers)
        if (block + pair) % 2:
            order.reverse()
        for broken in (True, False):
            version = 6 + 2*(pair+1) + int(not broken)
            expected = published(uri, version, broken)
            for name in order:
                reports, ns = edit(servers[name], uri, version, broken)
                want = dict(peer_reports) if name == 'ordinary' and broken_peers else {}
                assert reports == {**want, uri: expected}, (name, reports, version)
                if pair >= 0:
                    rows.append(dict(block=block, pair=pair, peers='broken' if broken_peers else 'healthy',
                                     state='break' if broken else 'repair', arm=name, ns=ns, notices=len(reports)))
    return rows


def summarize(rows):
    result = []
    for block in sorted({r['block'] for r in rows}):
        for peers in ('healthy', 'broken'):
            for state in ('break', 'repair'):
                group = [r for r in rows if (r['block'], r['peers'], r['state']) == (block, peers, state)]
                pairs = [(r['pair'], r['arm']) for r in group]
                assert len(set(pairs)) == len(group) == 2*PAIRS
                times = dict(zip(pairs, (r['ns'] for r in group)))
                a, b = [[times[i, k] for i in range(PAIRS)] for k in ('ordinary', 'candidate')]
                ratios = sorted(y/x for x, y in zip(a, b))
                result.append(dict(block=block, peers=peers, state=state, ordinaryNs=median(a),
                                   candidateNs=median(b), pairedRatio=median(ratios), band=[ratios[2], ratios[-3]]))
    assert len(result) == 8
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ordinary', type=Path)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    cmds = {k: [p.resolve(strict=True), 'lsp'] for k, p in vars(args).items()}
    digests = {}
    for k, (p, _) in cmds.items():
        with p.open('rb') as f:
            assert f.read(4) == b'\x7fELF', p
            f.seek(0)
            digests[k] = hashlib.file_digest(f, 'sha256').hexdigest()
    assert digests['ordinary'] != digests['candidate']
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(120)
    rows = []
    with tempfile.TemporaryDirectory(prefix='vive-notices-') as tmp:
        root = Path(tmp).resolve()
        for cmd in cmds.values():
            with session(cmd) as srv:
                missing_dependency(srv, root)
                # Closing the last diagnostic owner clears the old URI, now unversioned.
                barrier = root / 'left.vive'
                srv.open(barrier, SEED.read_text())
                owner = (root / 'middle.vive').as_uri()
                cleared, _ = srv.update('didClose', {'textDocument': {'uri': owner}}, barrier.as_uri())
                assert cleared[owner] == {'uri': owner, 'diagnostics': []}, cleared
        text = SEED.read_text()
        target = root / 'left.vive'
        peers = [root / f'peer{i}.vive' for i in range(PEERS)]
        inputs = {target: text, **{p: text.replace('named.left', p.stem) for p in peers}}
        for p, source in inputs.items():
            p.write_text(source)
        for block in range(2):
            for broken in ((False, True) if block == 0 else (True, False)):
                with ExitStack() as stack:
                    names = list(cmds) if block == 0 else list(reversed(cmds))
                    active = {k: stack.enter_context(session(cmds[k])) for k in names}
                    # Independent of launch order, alternate the first timed arm.
                    rows.extend(run({k: active[k] for k in cmds}, [target, *peers], text, broken, block))
        assert all(p.read_text() == source for p, source in inputs.items())
    signal.alarm(0)
    print(json.dumps(dict(sha256=digests, samples=rows, summary=summarize(rows))))


if __name__ == '__main__':
    main()
