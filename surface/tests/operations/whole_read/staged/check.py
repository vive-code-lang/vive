#!/usr/bin/env python3
"""Replay the staged read and its independent allocation observer."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[4]))

from surface.tests.operations.read_receiver import CORE, PROTOCOL, replace_once, replay, write_pair
from surface.tools.native_frontend import Diagnostic, request


def qualify(root):
    corpus = json.loads((HERE / 'cases.json').read_text())
    allocation = dict(allocation_allowed={k: v for k, v in corpus['native_success'].items() if k != 'ok'},
                      allocation_denied=corpus['allocation_denial'])
    client = (HERE / 'client.vive').read_text()
    client = replace_once(client, f'"{os.path.relpath(PROTOCOL, HERE)}"', 'protocol')
    base = PROTOCOL.read_text() + '\n' + (HERE / 'driver.vive.inc').read_text()
    marker = '  unpack source p data\n  call matches p n else wrong'
    early = '  unpack source p data\n  set written value\n  buffer.exchange data 0 written else wrong\n  call matches p n else wrong'
    mutations = {'mislabel-retirement': (replace_once(base, 'set route 3', 'set route 2'), 2),
                 'write-before-target-validation': (replace_once(base, marker, early), 0)}
    symbol = 'vive_staged_observe'
    count = replay(root / 'baseline', base, client, symbol, HERE / 'observer.c', allocation, corpus['cases'])
    for control in corpus['policy_controls']:
        label = control['id']
        source, wrong = mutations[label]
        field = corpus['outputs'].index(control['required_difference'])
        rows = []
        for case in corpus['cases']:
            words = case['words'].copy()
            if words[0] == corpus['paths'][control['case']]:
                assert words[field] != wrong
                words[field] = wrong
            rows.append(dict(case, words=words))
        count += replay(root / label, source, client, symbol, HERE / 'observer.c', allocation, rows)

    reasons = {'missing-ack': 'expects 4 arguments', 'recycle-late': 'expected Settled',
               'merge-reuse-retired': 'not definitely live'}
    for control in corpus['misuse_controls']:
        label = control['id']
        out = root / label
        out.mkdir()
        path = write_pair(out, replace_once(base, control['old'], control['new']), client)
        try:
            request('check', path=path)
        except Diagnostic as exc:
            assert exc.code == 'S_CORE_REJECTED' and reasons[label] in str(exc), exc
        else:
            raise AssertionError(label)
        result = subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', path, 'fixture_observe', symbol],
                                text=True, capture_output=True)
        assert result.returncode and not result.stdout and reasons[label] in result.stderr, result
    return count


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', required=True, type=Path)
    count = qualify(parser.parse_args().artifacts.resolve())
    print(f'{count} Reference and {2 * count} native histories matched. All three misuses refused.')
