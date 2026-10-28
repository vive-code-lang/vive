#!/usr/bin/env python3
"""Count pinned forwarding sources only after both independent receiver gates."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tests.operations.split.evidence import expand_literal, validate


def read(path):
    return json.loads(path.read_text())


def pinned(revision, path):
    return subprocess.check_output(['git', 'show', revision+':'+path], cwd=ROOT, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--surface-report', type=Path, required=True,
                        help='clean committed-source actual Surface receiver report')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    surface = read(args.surface_report)
    validate(surface, surface=True)
    results = ROOT/'docs/spec/results'
    core = expand_literal(read(results/'surface-operation-split-compact.json'),
                          read(results/'surface-operation-split-literal.json'))
    assert surface['observations'] == core['observations'], 'the finite receivers must agree'
    sources = {'surface': 'surface/tests/operations/split/forwarding-candidate.vive',
               'core': 'surface/tests/operations/split/direct-literal.vive'}
    shared = {'provider': 'core/bench/resource/owned-read/protocol.vive',
              'test_forwarder': 'surface/tests/operations/split/forward.vive.inc',
              'test_driver': 'surface/tests/operations/split/driver.vive.inc',
              'observer': 'surface/tests/operations/split/observer.c',
              'oracle': 'surface/tests/operations/split/cases.json'}
    pins = {'surface': surface['source_revision'], 'core': core['source_revision']}
    clients = {side: pinned(pins[side], path) for side, path in sources.items()}
    common = {}
    for role, path in shared.items():
        a, b = (pinned(pins[side], path) for side in ('surface', 'core'))
        assert a == b, 'changed shared '+role+' requires a new deliberate comparison'
        common[role] = a
    counts = {}
    for codec in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(codec)
        count = lambda text: len(encoding.encode(text, disallowed_special=()))
        client = {side: count(text) for side, text in clients.items()}
        inventory = {role: count(text) for role, text in common.items()}
        # Report each shared cost instead of hiding it in a prelude or assuming
        # unlimited reuse. Test scaffolding is distinct from the authored unit.
        with_provider = {side: value+inventory['provider'] for side, value in client.items()}
        with_receiver = {side: value+sum(inventory[role] for role in
            ('provider', 'test_forwarder', 'test_driver')) for side, value in client.items()}
        counts[codec] = dict(client=client, shared_inventory=inventory,
            client_ratio=client['surface']/client['core'], including_provider=with_provider,
            including_provider_ratio=with_provider['surface']/with_provider['core'],
            including_receiver_sources=with_receiver,
            including_receiver_ratio=with_receiver['surface']/with_receiver['core'])
    report = dict(status='counted-after-matched-finite-receivers',
        study='one-operation-private-forwarding-source-accounting',
        accounting_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_revisions=pins, source_paths=sources, shared_paths=shared,
        tiktoken=tiktoken.__version__, counts=counts,
        minimum_gate_established=False, whole_agent_cost='unmeasured',
        limitations=[
            'One published development operation, not a preregistered held-out corpus or complete lifecycle client.',
            'Every authored byte, import and comment is counted; each listed file is tokenized separately.',
            'Shared provider and receiver scaffolding costs are explicit; no reuse or cached-context assumption.',
            'The same six baseline cases, real allocation denial and three policy mutations agree; this is finite evidence, not general equivalence.',
            'Teaching, provider-query/context replies, tool envelopes, repairs, failures and model usage are not measured.',
            'Generated Core is an execution artifact, not the independently authored Core baseline.',
            'No runtime, binary-size, production syntax or application-parity conclusion follows.',
        ])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
