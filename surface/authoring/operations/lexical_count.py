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
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    runs = {'selector': args.selector_run, 'explicit-exits': args.explicit_run}
    reports = {name: read(path / 'report.json') for name, path in runs.items()}
    for name, report in reports.items(): validate(report, source=name)
    selector = reports['selector']; revision = selector['source_revision']
    assert revision == reports['explicit-exits']['source_revision']
    for label in ('hand-core-reference', 'baseline-reference', 'baseline-clang_O0-run',
                  'baseline-clang_O2-run', 'baseline-sanitized-run'):
        receipts = [next(c for c in r['commands'] if c['label'] == label) for r in reports.values()]
        assert receipts[0] == receipts[1]
    core = pinned(revision, PEER + 'finish.vive.in')
    assert (args.selector_run / 'hand-core/client.vive').read_text() == 'import provider.vive\n' + core
    core_client = 'import provider.vive\n' + core
    wrapper_path = LEXICAL + 'wrapper.vive.inc'
    wrapper = pinned(revision, wrapper_path)
    old = 'call surface_finish_read slot both target ack kind payload identity receipt'
    new = 'call surface_finish slot both target ack identity kind payload receipt'
    assert wrapper.count(old) == 1; wrapper = wrapper.replace(old, new)
    authored, emitted = {}, {}
    for name, run in runs.items():
        authored[name] = pinned(revision, LEXICAL + 'source/' + name + '.vive')
        assert authored[name] == (run / 'baseline/candidate.vive').read_text()
        generated = (run / 'baseline/client.vive').read_text()
        assert generated.endswith('\n' + wrapper)
        emitted[name] = generated.removesuffix('\n' + wrapper)
    assert emitted['selector'] == emitted['explicit-exits']
    paths = dict(provider='core/bench/resource/owned-read/protocol.vive', handlers=PEER + 'fixture.vive.in',
                 entry=PEER + 'entry.vive.in', reference_observer=PEER + 'Trace.lean', native_observer=PEER + 'host.c',
                 oracle=LEXICAL + 'cases.json')
    shared = {name: pinned(revision, path) for name, path in paths.items()}
    for run in runs.values():
        assert (run / 'baseline/provider.vive').read_text() == shared['provider'] + shared['handlers']
        assert (run / 'baseline/entry.vive').read_text() == 'import provider.vive\nimport client.vive\n' + shared['entry']
    # Entry import scaffolding is real shared source, not a free prelude.
    shared['entry'] = 'import provider.vive\nimport client.vive\n' + shared['entry']
    query = json.loads(next(c['stdout'] for c in selector['commands'] if c['label'] == 'baseline-query'))
    context = dict(request={'operations': OPERATIONS}, reply={'limits': LIMITS, 'declarations': select(query, OPERATIONS)})
    counts = {}
    for codec in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(codec)
        count = lambda s: len(encoding.encode(s, disallowed_special=()))
        structured = lambda value: count(json.dumps(value, separators=(',', ':')))
        inventory = {name: count(text) for name, text in shared.items()}
        clients = {'core': count(core_client), **{name: count(text) + count(wrapper) for name, text in authored.items()}}
        complete = {name: value + inventory['handlers'] + inventory['entry'] for name, value in clients.items()}
        context_tokens = sum(structured(v) for v in context.values())
        with_context = {name: value + context_tokens for name, value in complete.items()}
        contract_tokens = structured(selector['contracts']['baseline'])
        counts[codec] = dict(source={name: count(s) for name, s in authored.items()},
            authored_core=count(core_client), surface_adapter=count(wrapper), shared=inventory,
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
        authored_core=PEER + 'finish.vive.in', authored_surface=[LEXICAL + 'source/' + n + '.vive' for n in authored],
        adapter=dict(path=wrapper_path, old=old, new=new), context=context, counts=counts, minimum_gate_established=False,
        limits=['Existing independent Core control, not a strongest-Core or held-out acceptance baseline.',
                'Matched finite inputs use value zero. Core control has a general value input; Surface specializes zero and preserves the test adapter input.',
                'Every source byte, comment and import is counted; files are tokenized separately. Shared handlers include actual sampling, setup and cleanup.',
                'The Surface test adapter is charged in full. Generated Core is separately disclosed, never substituted for the independent baseline.',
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
