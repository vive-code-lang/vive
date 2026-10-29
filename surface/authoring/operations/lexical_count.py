#!/usr/bin/env python3
"""Inventory qualified lexical clients without hiding adapters or shared handlers."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.authoring.operations.count import pinned, read
from surface.authoring.operations.context_cards import LIMITS, select
from surface.tests.operations.whole_read.lexical.evidence import validate

LEXICAL = 'surface/tests/operations/whole_read/lexical/'
PEER = 'core/bench/resource/read-continuations/'
OPERATIONS = ['target_first', 'late_ack', 'recycle', 'on_pending', 'on_late', 'on_ready', 'on_retired']


def main():
    assert __debug__ and tiktoken.__version__ == '0.12.0'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selector-run', type=Path, required=True)
    parser.add_argument('--explicit-run', type=Path, required=True)
    parser.add_argument('--direct-core-run', type=Path, help='qualify the adapter-free same-module entry against fixed-zero Core')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    runs = {'selector': args.selector_run, 'explicit-exits': args.explicit_run}
    reports = {name: read(path / 'report.json') for name, path in runs.items()}
    for name, report in reports.items(): validate(report, source=name)
    selector = reports['selector']; revision = selector['source_revision']
    assert revision == reports['explicit-exits']['source_revision']
    direct = args.direct_core_run is not None
    assert all(bool(r.get('direct_entry')) == direct for r in reports.values())
    if direct:
        control = read(args.direct_core_run / 'report.json'); validate(control, compact_core=True)
        assert control['source_revision'] == revision
        for variant in ('hand-core', *[v['id'] for v in control['variants']]):
            for suffix in ('-reference', '-clang_O0-run', '-clang_O2-run', '-sanitized-run'):
                old = next(c for c in control['commands'] if c['label'] == variant + suffix)
                new = next(c for c in selector['commands'] if c['label'] == variant + suffix)
                assert old['stdout'] == new['stdout']
    for label in ('hand-core-reference', 'baseline-reference', 'baseline-clang_O0-run',
                  'baseline-clang_O2-run', 'baseline-sanitized-run'):
        receipts = [next(c for c in r['commands'] if c['label'] == label) for r in reports.values()]
        assert receipts[0] == receipts[1]
    core_path = LEXICAL + 'direct/finish.vive' if direct else PEER + 'finish.vive.in'
    core = pinned(revision, core_path)
    assert (args.selector_run / 'hand-core/client.vive').read_text() == 'import provider.vive\n' + core
    core_client = 'import provider.vive\n' + core
    wrapper_path = LEXICAL + 'wrapper.vive.inc'
    wrapper = pinned(revision, wrapper_path)
    old = 'call surface_finish_read slot both target ack kind payload identity receipt'
    new = 'call surface_finish slot both target ack identity kind payload receipt'
    assert wrapper.count(old) == 1; wrapper = '' if direct else wrapper.replace(old, new)
    authored, emitted = {}, {}
    for name, run in runs.items():
        authored[name] = pinned(revision, LEXICAL + 'source/' + name + '.vive')
        assert authored[name] == (run / 'baseline/candidate.vive').read_text()
        generated = (run / 'baseline/client.vive').read_text()
        if not direct: assert generated.endswith('\n' + wrapper)
        emitted[name] = generated if direct else generated.removesuffix('\n' + wrapper)
    assert emitted['selector'] == emitted['explicit-exits']
    paths = dict(provider='core/bench/resource/owned-read/protocol.vive', handlers=PEER + 'fixture.vive.in',
                 entry=PEER + 'entry.vive.in', reference_observer=PEER + 'Trace.lean', native_observer=PEER + 'host.c',
                 oracle=LEXICAL + 'cases.json')
    shared = {name: pinned(revision, path) for name, path in paths.items()}
    entries = {}
    for name, run in runs.items():
        assert (run / 'baseline/provider.vive').read_text() == shared['provider'] + shared['handlers']
        entry = shared['entry']
        old_call = '  set word 0\n  call finish_read slot both target ack word kind payload identity receipt else bad_slot'
        if direct:
            assert entry.count(old_call) == 1
            entry = entry.replace(old_call, '  call surface_finish slot both target ack identity kind payload receipt else bad_slot')
            assert (run / 'baseline/entry.vive').read_text() == emitted[name] + '\n' + entry
        else:
            entry = 'import provider.vive\nimport client.vive\n' + entry
            assert (run / 'baseline/entry.vive').read_text() == entry
        entries[name] = entry
    # Entry import scaffolding is real shared source, not a free prelude.
    shared['entry'] = 'import provider.vive\nimport client.vive\n' + shared['entry']
    entries['core'] = shared['entry']
    if direct:
        entries['core'] = entries['core'].replace(old_call, '  call finish_read slot both target ack kind payload identity receipt else bad_slot')
        assert entries['core'] == (args.direct_core_run / 'baseline/entry.vive').read_text()
    query = json.loads(next(c['stdout'] for c in selector['commands'] if c['label'] == 'baseline-query'))
    context = dict(request={'operations': OPERATIONS}, reply={'limits': LIMITS, 'declarations': select(query, OPERATIONS)})
    counts = {}
    for codec in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(codec)
        count = lambda s: len(encoding.encode(s, disallowed_special=()))
        structured = lambda value: count(json.dumps(value, separators=(',', ':')))
        inventory = {name: count(text) for name, text in shared.items()}
        clients = {'core': count(core_client), **{name: count(text) + count(wrapper) for name, text in authored.items()}}
        entry_counts = {name: count(text) for name, text in entries.items()}
        complete = {name: value + inventory['handlers'] + entry_counts[name] for name, value in clients.items()}
        context_tokens = sum(structured(v) for v in context.values())
        with_context = {name: value + context_tokens for name, value in complete.items()}
        contract_tokens = structured(selector['contracts']['baseline'])
        counts[codec] = dict(source={name: count(s) for name, s in authored.items()},
            authored_core=count(core_client), surface_adapter=count(wrapper), shared=inventory,
            actual_entries=entry_counts,
            client_including_adapter=clients, client_surface_over_core={name: clients[name] / clients['core'] for name in authored},
            complete_authored_client=complete,
            complete_surface_over_core={name: complete[name] / complete['core'] for name in authored},
            shared_selected_context=context_tokens, plus_context=with_context,
            plus_context_surface_over_core={name: with_context[name] / with_context['core'] for name in authored},
            surface_resolved_contract=contract_tokens,
            plus_context_and_surface_contract={name: n + (0 if name == 'core' else contract_tokens) for name, n in with_context.items()},
            all_listed_source_and_context={name: n + inventory['provider'] + inventory['reference_observer'] +
                inventory['native_observer'] + inventory['oracle'] for name, n in with_context.items()},
            generated_core=count(emitted['selector']))
    study = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/authoring/operations/lexical_count.py'], cwd=ROOT, text=True).strip()
    record = dict(status='counted-after-matched-finite-receivers', study_revision=study,
        receiver_source_and_tools=revision, tiktoken=tiktoken.__version__, shared_paths=paths,
        authored_core=core_path, authored_surface=[LEXICAL + 'source/' + n + '.vive' for n in authored],
        direct_entry=direct, adapter=None if direct else dict(path=wrapper_path, old=old, new=new),
        context=context, counts=counts, minimum_gate_established=False,
        limits=['Existing independent Core control, not a strongest-Core or held-out acceptance baseline.',
                ('Both clients fix the value to zero. Surface test probe is colocated with its private generated unit; actual entry composition is charged, not a public admission feature.' if direct else
                 'Matched finite inputs use value zero. Core control has a general value input; Surface specializes zero and preserves the test adapter input.'),
                'Every source byte, comment and import is counted; files are tokenized separately. Shared handlers include actual sampling, setup and cleanup.',
                ('No test adapter remains. Each actual authored entry is charged separately; the shared inventory retains the original entry as a historical reference.' if direct else
                 'The Surface test adapter is charged in full. Generated Core is separately disclosed, never substituted for the independent baseline.'),
                'Selected custody context covers all seven client calls, not every fixture helper. Equal context and extra Surface resolved-contract costs are separately shown.',
                'Reference observer selection and retained edit fixtures are test tooling, not free compiler language features.',
                'No runtime, binary-size, public-admission or whole-agent-cost result. Envelopes, reasoning, retrieval, teaching and repairs are unmeasured.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({name: {k: row[k] for k in ('source', 'surface_adapter', 'client_including_adapter',
        'complete_authored_client', 'complete_surface_over_core', 'shared_selected_context', 'plus_context_surface_over_core')}
        for name, row in counts.items()}, indent=2))


if __name__ == '__main__':
    main()
