#!/usr/bin/env python3
"""Offline, lossless contract retrieval accounting from qualified query receipts."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.authoring.operations.context_cards import LIMITS, TABLE_LEGEND, select, tabulate, untabulate
from surface.authoring.operations.count import pinned, read
from surface.tests.operations.split.evidence import validate


def serialized(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=False)


def main():
    if not __debug__:
        raise SystemExit('context accounting requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    here = ROOT/'surface/authoring/operations'
    cases = read(here/'context-cases.json')
    report_path = 'docs/spec/results/surface-operation-continuation-probe.json'
    record = read(ROOT/report_path)
    validate(record, body_probe=True, continuation=True)
    core = read(ROOT/'docs/spec/results/surface-operation-composition-compact.json')
    validate(core, composition_compact=True)
    assert record['observations'] == core['observations']
    queries = {c['label'].removesuffix('-body-query'): json.loads(c['stdout'])
               for c in record['commands'] if c['label'].endswith('-body-query')}
    baseline = queries['baseline']
    provider_path = 'core/bench/resource/owned-read/protocol.vive'
    provider = pinned(record['source_revision'], provider_path)
    assert provider == pinned(core['source_revision'], provider_path)
    client_paths = {'surface_probe': 'surface/tests/operations/composition/continuation-candidate.vive',
                    'core': 'surface/tests/operations/composition/compact.vive'}
    clients = {side: pinned(pin, client_paths[side]) for side, pin in
               [('surface_probe', record['source_revision']), ('core', core['source_revision'])]}
    encodings = {n: tiktoken.get_encoding(n) for n in ('cl100k_base', 'o200k_base')}
    tasks = []
    for case in cases['cases']:
        selected = select(baseline, case['operations'])
        assert [p['name'] for p in selected['procedures']] == case['operations']
        assert [n['name'] for n in selected['nominals']] == case['nominals']
        for procedure in selected['procedures']:
            assert procedure['name'] not in cases['excluded_authority']
            for edge, expected in case['roles'].get(procedure['name'], {}).items():
                assert [f['name'] for f in procedure['formals'] if f[edge]] == expected
        table = tabulate(selected)
        assert untabulate(table) == selected
        replies = {name: dict(scope='ordinary custody declarations', limits=LIMITS,
                              declaration_query=value) for name, value in
                   [('full_json', baseline), ('selected_json', selected), ('selected_table', table)]}
        replies['selected_table']['legend'] = TABLE_LEGEND
        requests = {name: dict(command='offline-contract-retrieval', source=provider_path, format=name)
                    for name in replies}
        for name in ('selected_json', 'selected_table'):
            requests[name]['operations'] = case['operations']
        counts = {}
        for codec, encoding in encodings.items():
            count = lambda text: len(encoding.encode(text, disallowed_special=()))
            formats = {}
            for name, reply in replies.items():
                request_tokens, reply_tokens = count(serialized(requests[name])), count(serialized(reply))
                total = request_tokens+reply_tokens
                formats[name] = dict(request=request_tokens, reply=reply_tokens, total=total,
                                     plus_provider_source=total+count(provider))
                if case['id'] == 'target-result':
                    with_client = {side: total+count(text) for side, text in clients.items()}
                    formats[name]['plus_client_only'] = with_client
                    formats[name]['surface_over_core_plus_client'] = with_client['surface_probe']/with_client['core']
            counts[codec] = dict(formats=formats, provider_source=count(provider),
                selected_json_over_full=formats['selected_json']['total']/formats['full_json']['total'],
                selected_table_over_full=formats['selected_table']['total']/formats['full_json']['total'],
                table_over_selected_json=formats['selected_table']['total']/formats['selected_json']['total'])
        tasks.append(dict(id=case['id'], operations=case['operations'], nominal_names=case['nominals'],
                          requests=requests, counts=counts))

    drift = []
    for mutant in cases['same_contract_different_behavior']:
        assert queries[mutant] == baseline, 'this control must retain the complete declaration query'
        changed = {}
        for profile in ('reference', 'clang_O2'):
            good, bad = (record['observations'][name+'-'+profile] for name in ('baseline', mutant))
            key = (lambda row: tuple(row['inputs'])) if profile == 'reference' else (
                lambda row: (row['case'], row['denied']))
            baseline_rows = {key(row): row for row in good}
            assert len(baseline_rows) == len(good) and len({key(row) for row in bad}) == len(bad)
            assert all(key(row) in baseline_rows for row in bad)
            differences = sum(baseline_rows[key(row)] != row for row in bad)
            assert differences > 0
            # Native mutant controls exercise allocation-allowed runs; baseline
            # allocation-denied observations remain in the original receiver.
            changed[profile] = dict(compared=len(bad), different=differences)
        drift.append(dict(mutant=mutant, identical_complete_query=True, differing_observations=changed))
    changes = subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/authoring/operations', 'surface/tests/component/test_operation_context.py'], cwd=ROOT, text=True).splitlines()
    result = dict(status='dirty-preflight' if changes else 'counted-offline-checked-context',
        accounting_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        working_changes=changes, tokenizer='tiktoken '+tiktoken.__version__,
        source_revision=record['source_revision'], core_control_revision=core['source_revision'],
        query_receipt=dict(path=report_path, label='baseline-body-query'),
        provider_path=provider_path, client_paths=client_paths,
        limits=LIMITS, table_legend=TABLE_LEGEND, tasks=tasks, semantic_drift=drift,
        minimum_gate_established=False, whole_agent_cost='unmeasured', public_tool_changed=False,
        limitations=[
            'Offline materialized requests/replies from historical actual query receipts; no fresh tool or agent run.',
            'Both languages receive the same formats and common context charge; the source body is an experimental probe.',
            'Selected declarations retain every field and transitive nominal; tables round-trip exactly and charge their legend.',
            'Provider source is reported separately and in an additive subtotal, not assumed free or required in full.',
            'Client-plus-context is a one-fragment diagnostic, not a complete settlement implementation.',
            'Tool transport/schema, storage semantics, provider dependencies, receiver, teaching, reasoning and repairs are excluded.',
            'Types do not establish behavior: both admitted stale-event mutations retain the entire query but fail independent observations.',
            'No production context format, syntax freeze, whole-agent saving or runtime improvement is established.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], tasks=[dict(id=t['id'], counts=t['counts']) for t in tasks],
                          semantic_drift=drift), indent=2))


if __name__ == '__main__':
    main()
