#!/usr/bin/env python3
"""Replay file histories through public imports and explicitly forwarded calls."""
import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from surface.tests.modules.resources.replay import PROFILES, check_native, scripted
from surface.tests.resource_forwarding_fixtures import CORPUS, cases_for, fixture, inputs_for

# The physical observer supplies two inputs even when the first is bound.
ADAPTER = '''#include <stdbool.h>
#include <stdint.h>
extern bool vive_bound(uint64_t,uint64_t*,uint64_t*,uint64_t*,uint64_t*);
bool vive_nested(uint64_t flow,uint64_t value,uint64_t*a,uint64_t*b,uint64_t*c,uint64_t*d) {
  (void)flow; return vive_bound(value,a,b,c,d);
}
'''


def controls(work):
    program, provider = fixture(work)
    physical = provider.read_bytes()
    cases = {case['id']: case for case in cases_for('run')}

    def check(entry, case, changed):
        assert changed != case['expected']
        observed = {**case, 'expected': changed}
        provider.write_bytes(physical)
        adapter = ADAPTER if CORPUS['entries'][entry] is not None else ''
        check_native(work, program, provider, entry, [observed], adapter, ['O2'])
        scripted(program, provider, [(entry, inputs_for(entry, case), observed)])

    client = program.with_name('alias.vive')
    original = client.read_text()
    client.write_text(original.replace('flow: 0', 'flow: 3'))
    check('ordinary', cases['ordinary-value-five'], cases['trap-flow-3']['expected'])
    client.write_text(original)

    policy = work / CORPUS['dependencies'] / 'policy.vive'
    policy.write_text(policy.read_text().replace('result = read(edit first)?',
                                                 'result = read(edit second)?'))
    case = cases['ordinary-0-distinct']
    events = list(case['expected']['events'])
    events[2] = 'read:inner:ok:9'
    check('run', case, {**case['expected'], 'words': [0, 9, 0, 0], 'events': events})
    print('PASS bound flow and changed owner, 2 Reference / 2 native')


def replay(work, draft=None):
    for root in CORPUS['roots']:
        path = work / root
        path.mkdir()
        program, provider = fixture(path, root, draft)
        trials = []
        for entry, flow in CORPUS['entries'].items():
            cases = cases_for(entry)
            check_native(path, program, provider, entry, cases, ADAPTER if flow is not None else '')
            trials.extend((entry, inputs_for(entry, row), row) for row in cases)
        scripted(program, provider, trials)
        count = len(trials)
        print(f'PASS {root}, {count} Reference / {count * len(PROFILES)} native')
    if draft is None:
        controls(work / 'mutated')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--migrated', action='store_true', help='migrate the original clients and provider')
    args = parser.parse_args()
    from scripts.migrate491.build import observer
    with tempfile.TemporaryDirectory() as directory:
        replay(Path(directory), observer() if args.migrated else None)
