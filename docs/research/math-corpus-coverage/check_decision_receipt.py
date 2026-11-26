#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare the receipt pilot with cold Core decisions and manual expectations."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_experiments import CORE

FIXTURES = CORE / 'tests/integration/linked_calls'


def verify(lean, work):
    caller = work / 'decision-receipt.vive'
    provider = work / 'original.vive'
    twin = work / 'twin.vive'
    link = work / 'decision-provider.vive'
    original = (FIXTURES / link.name).read_text()
    root = (FIXTURES / caller.name).read_text()
    caller.write_text(root)
    provider.write_text(original)
    twin.write_text(original)
    link.symlink_to(provider.name)
    unrelated = work / 'unloaded.vive'
    unrelated.write_text('# original\n')

    def revision():
        # A caller-supplied workspace ID, not a claim about an executable build.
        files = [caller, provider, twin, unrelated]
        state = [(p.name, p.read_text()) for p in files] + [(link.name, str(link.readlink()))]
        return hashlib.sha256(json.dumps(state).encode()).hexdigest()

    def ask(proc, *, mode, profile='normal', value=5):
        req = {'revision': revision(), 'profile': profile, 'input': value, 'mode': mode}
        proc.stdin.write(json.dumps(req) + '\n')
        proc.stdin.flush()
        line = proc.stdout.readline()
        assert line, 'receipt runner closed stdout'
        try:
            row = json.loads(line)
        except json.JSONDecodeError as error:
            raise AssertionError(line.rstrip()) from error
        assert row['status'] != 'error', row
        return row

    args = [lean, '--run', '--', 'tools/DecisionReceipt.lean', caller]
    with subprocess.Popen(args, cwd=CORE, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as warm, \
            subprocess.Popen(args, cwd=CORE, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as cold:
        def check(status, outcome, *, mode='footprint', origin=provider, local=False, **kwargs):
            row = ask(warm, mode=mode, **kwargs)
            fresh = ask(cold, mode='cold', **kwargs)
            assert (row['status'], fresh['status']) == (status, 'computed'), (row, fresh)
            assert row['outcome'] == fresh['outcome'] == outcome, (row, fresh)
            assert row['lookup'] == fresh['lookup'] and row['keyFingerprint'] == fresh['keyFingerprint'], (row, fresh)
            lookup = row['lookup']
            assert lookup['checkedOrigin'] == lookup['selected']['path'] == str(origin), lookup
            assert (lookup['local'] is not None) is local and lookup['imported'] is not None, lookup
            assert lookup['site'] == {'line': 4, 'column': 3} and lookup['spelling'] == 'choose', lookup
            assert lookup['entry'] == [['value', True], ['out', False]], lookup
            assert lookup['selected'] == lookup['local' if local else 'imported'], lookup
            assert lookup['ok'] == ['value', 'out'] and lookup['err'] == ['value'], lookup
            assert fresh['producer'] == fresh['observed'] == revision()
            return row

        refused = {'ok': False, 'outputs': []}
        baseline = check('computed', refused)
        assert check('reused', refused, mode='full') == baseline | {'status': 'reused'}
        unrelated.write_text('# only an unloaded file changed\n')
        replay = check('reused', refused)
        assert replay['producer'] == baseline['producer'] != replay['observed'] == revision()
        assert check('computed', refused, mode='full')['producer'] == revision()
        limited = check('computed', refused, profile='limited')
        assert limited['keyFingerprint'] != baseline['keyFingerprint']
        check('reused', refused, profile='limited')
        check('computed', {'ok': True, 'outputs': [['out', 16]]}, profile='limited', value=6)

        before_body = check('computed', refused)
        provider.write_text(original.replace('eq value 5', 'eq value 7', 1))
        changed = check('computed', {'ok': True, 'outputs': [['out', 15]]})
        assert changed['lookup'] == before_body['lookup'] and changed['keyFingerprint'] != before_body['keyFingerprint']
        provider.write_text(original)
        one = check('computed', refused)
        link.unlink()
        link.symlink_to(twin.name)
        other = check('computed', refused, origin=twin)
        assert other['keyFingerprint'] != one['keyFingerprint'] and provider.read_bytes() == twin.read_bytes()
        caller.write_text(root + '\nprivate proc choose in value:word out?:word ok = out err =\n'
                                   '  add out value 100\n  return ok\nend\n')
        shadow = check('computed', {'ok': True, 'outputs': [['out', 105]]}, origin=caller, local=True)
        assert shadow['lookup']['imported']['path'] == str(twin), shadow
        caller.write_text(root.replace('return ok', 'fault'))
        for p, mode in [(warm, 'footprint'), (cold, 'cold')]:
            assert ask(p, mode=mode) == {
                'status': 'unsupported', 'reason': 'outside the checked scalar decision profile'
            }
            p.stdin.close()
            assert p.wait(timeout=10) == 0
    print('Receipt: 12 warm/cold decisions, 2 unsupported queries; checked shadow, retarget, profile and body invalidation')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 check_decision_receipt.py LEAN (assertions enabled)')
    with tempfile.TemporaryDirectory(prefix='vive-decision-receipt-') as directory:
        verify(Path(sys.argv[1]).resolve(), Path(directory))
