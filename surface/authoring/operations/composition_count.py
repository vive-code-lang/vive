#!/usr/bin/env python3
"""Count qualified experimental body source against the admitted compact Core."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.authoring.operations.count import pinned, read
from surface.tests.operations.split.evidence import validate


def main():
    if not __debug__:
        raise SystemExit('source accounting requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--continuation', action='store_true', help='count the separately qualified direct-continuation form')
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    results = ROOT/'docs/spec/results'
    body = read(results/('surface-operation-continuation-probe.json' if args.continuation else 'surface-operation-body-probe.json'))
    core = read(results/'surface-operation-composition-compact.json')
    validate(body, body_probe=True, continuation=args.continuation); validate(core, composition_compact=True)
    assert body['observations'] == core['observations'], 'finite receiver disagreement'
    pins = {'body_probe': body['source_revision'], 'core': core['source_revision']}
    prefix = 'surface/tests/operations/composition/'
    clients = {'body_probe': prefix+('continuation-candidate.vive' if args.continuation else 'body-candidate.vive'),
               'core': prefix+'compact.vive'}
    adapters = {'body_probe': prefix+'forward.vive.inc', 'core': prefix+'compact-forward.vive.inc'}
    shared = {'provider': 'core/bench/resource/owned-read/protocol.vive',
              'driver': prefix+'driver.vive.inc',
              'observer': 'surface/tests/operations/split/observer.c',
              'oracle': 'surface/tests/operations/split/cases.json'}
    texts = {side: dict(client=pinned(pin, clients[side]), adapter=pinned(pin, adapters[side]))
             for side, pin in pins.items()}
    common = {}
    for role, path in shared.items():
        a, b = (pinned(pin, path) for pin in pins.values())
        assert a == b, 'changed '+role+' needs deliberate comparison'
        common[role] = a
    counts = {}
    for codec in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(codec)
        count = lambda text: len(encoding.encode(text, disallowed_special=()))
        sides = {side: {key: count(value) for key, value in pieces.items()} for side, pieces in texts.items()}
        inventory = {key: count(value) for key, value in common.items()}
        for side in sides.values():
            side['including_provider'] = side['client']+inventory['provider']
            side['including_receiver_sources'] = side['including_provider']+side['adapter']+inventory['driver']
        ratios = {key: sides['body_probe'][key]/sides['core'][key]
                  for key in ('client', 'including_provider', 'including_receiver_sources')}
        counts[codec] = dict(sides=sides, shared_inventory=inventory, body_over_core=ratios)
    report = dict(status='counted-after-matched-experimental-receivers',
        source_form='continuation' if args.continuation else 'explicit',
        accounting_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_revisions=pins, client_paths=clients, adapter_paths=adapters, shared_paths=shared,
        tiktoken=tiktoken.__version__, counts=counts, minimum_gate_established=False,
        public_surface_body_admitted=False, whole_agent_cost='unmeasured', limitations=[
            'One experimental parser path, not public Surface body admission or a held-out authoring study.',
            'All source bytes, imports and comments are counted; each file is tokenized separately.',
            'Core uses its short refusal continuation and ordinary private name; both sides explicitly release the buffer.',
            'Provider and adapter costs are visible, with no unlimited reuse or cached-context assumption.',
            'Teaching, query/context responses, tool envelopes, failures and repairs are not included.',
            'The driver still supplies receipts and settles the late duty; this is not a complete Surface lifecycle client.',
            'No runtime, binary-size, syntax-freeze or application-parity conclusion follows.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
