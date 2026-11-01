#!/usr/bin/env python3
"""Compare lossless context encodings with identical Core treatment and guidance."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.authoring.operations.context_cards import tabulate, untabulate, TABLE_LEGEND
from surface.authoring.operations.context_rows import pack, unpack, LEGEND
from surface.tests.retained_evidence.test_operation_lexical_direct import expand
from surface.tests.operations.whole_read.lexical.evidence import validate

serialize = lambda value: json.dumps(value, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def main():
    assert __debug__ and tiktoken.__version__ == '0.12.0'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    original = json.loads((ROOT / 'docs/research/results/direct-lexical-source-counts.json').read_text())
    receipts = json.loads((ROOT / 'docs/research/results/operation-lexical-direct.json').read_text())
    records = {r['profile']: expand(r) for r in receipts['profiles']}
    for name, record in records.items():
        validate(record, source={'selector': 'selector', 'explicit': 'explicit-exits', 'core': None}[name], compact_core=name == 'core')
        assert record['source_revision'] == original['receiver_source_and_tools']
    common = original['context']['reply']
    replies = {'declarations': common, 'plus_surface_bindings': {**common, 'surface': records['selector']['contracts']['baseline']}}
    encoded, requests, legends = {}, {}, {}
    for name in ('json', 'formal-rows', 'recursive-rows'):
        encoded[name], requests[name] = {}, {}
        legends[name] = {'json': '', 'formal-rows': TABLE_LEGEND, 'recursive-rows': LEGEND}[name]
        for scope, value in replies.items():
            request = {**original['context']['request'], 'format': name}
            if scope == 'plus_surface_bindings': request['surface_function'] = 'finish'
            requests[name][scope] = request
            if name == 'recursive-rows': wire = pack(value); recovered = unpack(wire)
            elif name == 'formal-rows':
                wire = {**value, 'declarations': tabulate(value['declarations'])}
                recovered = {**wire, 'declarations': untabulate(wire['declarations'])}
            else: wire = value; recovered = value
            assert serialize(recovered) == serialize(value)
            encoded[name][scope] = wire
    counts = {}
    for codec in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(codec)
        count = lambda s: len(encoding.encode(s, disallowed_special=()))
        clients = original['counts'][codec]['complete_authored_client']
        row = {}
        for name, scopes in encoded.items():
            costs = {}
            for scope, wire in scopes.items():
                costs[scope] = dict(request=count(serialize(requests[name][scope])),
                    reply=count(serialize(wire)), guidance=count(legends[name]))
                costs[scope]['total'] = sum(costs[scope].values())
            common_tokens = costs['declarations']['total']
            costs['equal_declarations_plus_complete_source'] = {side: clients[side] + common_tokens for side in ('core', 'selector')}
            extra = costs['plus_surface_bindings']['total']
            costs['optional_surface_bindings_plus_complete_source'] = {'core': clients['core'] + common_tokens, 'selector': clients['selector'] + extra}
            row[name] = costs
        for name, costs in row.items():
            for scope in replies:
                costs[scope]['ratio_to_json'] = costs[scope]['total'] / row['json'][scope]['total']
        counts[codec] = row
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/authoring/operations/context_rows.py', 'surface/authoring/operations/context_rows_count.py'], cwd=ROOT, text=True).strip()
    record = dict(status='counted-lossless-context-experiment', study_revision=revision,
        receiver_source_and_tools=original['receiver_source_and_tools'], tiktoken=tiktoken.__version__,
        source_inventory='docs/research/results/direct-lexical-source-counts.json',
        contexts=replies, requests=requests, guidance=legends, encoded=encoded, counts=counts,
        minimum_gate_established=False, public_protocol=False, authoring_trial=False,
        limits=['Both languages receive the same declaration encoding; request, reply, schema and decoder legend are all charged.',
                'Optional full Surface binding retrieval is a disclosed additional scenario, not a required per-task charge or equally complete Core binding analysis.',
                'Every key/list order and fact round-trips exactly, including unknown fields and missing versus null. This does not prove an agent will read the encoding correctly.',
                'Identical custody queries after provider body changes remain identical; behavior evidence is separate.',
                'Actual matched client, entry and handler source is included; reasoning, repair, teaching beyond the legend, transport, tools and codec implementation retrieval are unmeasured.',
                'Offline metadata only; no public tool format, native change, held-out cohort, paid authoring restart or whole-agent efficiency claim.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
