#!/usr/bin/env python3
"""Count complete staged clients, including the Core glue they still require."""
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
from surface.tests.operations.whole_read.staged.evidence import validate

BASE = 'surface/tests/operations/whole_read/staged/'
REPLACEMENTS = (
    ('target', 'call target_first slot both notice 0 data late', 'call surface_finish_target slot both notice data late'),
    ('ack', 'call late_ack slot late notice done', 'call surface_finish_ack slot late notice done'),
    ('recycle', 'call recycle slot done next', 'call surface_finish_recycle slot done next'),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core-run', type=Path, required=True)
    parser.add_argument('--surface-run', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert __debug__ and tiktoken.__version__ == '0.12.0'
    core = read(args.core_run / 'report.json'); surface = read(args.surface_run / 'report.json')
    validate(core); validate(surface, surface_units=True)
    assert core['source_revision'] == surface['source_revision']
    assert core['observations'] == surface['observations']
    revision = core['source_revision']
    client = pinned(revision, BASE + 'client.vive')
    assert client == (args.core_run / 'baseline/client.vive').read_text()
    glue, emitted, authored = client, [], {}
    for stage, old, new in REPLACEMENTS:
        assert glue.count(old) == 1
        glue = glue.replace(old, new)
        authored[stage] = pinned(revision, BASE + stage + '.vive')
        assert authored[stage] == (args.surface_run / ('baseline/' + stage + '.surface.vive')).read_text()
        unit = (args.surface_run / ('baseline/' + stage + '.unit.vive')).read_text()
        emitted.append('\n'.join(line for line in unit.splitlines() if not line.startswith('import ')))
    # Compare the accounting reconstruction with the actual qualified adapter.
    linked = glue + ''.join('\n' + body + '\n' for body in emitted)
    assert linked == (args.surface_run / 'baseline/client.vive').read_text()
    paths = dict(provider='core/bench/resource/owned-read/protocol.vive',
        driver=BASE + 'driver.vive.inc', observer=BASE + 'observer.c', oracle=BASE + 'cases.json')
    common = {role: pinned(revision, path) for role, path in paths.items()}
    query = json.loads(next(c for c in surface['commands'] if c['label'] == 'baseline-public-provider')['stdout'])
    selected = select(query, ['target_first', 'late_ack', 'recycle'])
    context = dict(request=dict(operations=['target_first', 'late_ack', 'recycle']),
                   reply=dict(limits=LIMITS, declarations=selected))
    counts = {}
    for name in ('cl100k_base', 'o200k_base'):
        codec = tiktoken.get_encoding(name)
        count = lambda text: len(codec.encode(text, disallowed_special=()))
        units = {stage: count(text) for stage, text in authored.items()}
        shared = {role: count(text) for role, text in common.items()}
        entry = dict(core=count(client), surface_units=sum(units.values()), surface_core_glue=count(glue))
        complete = dict(core=entry['core'] + shared['driver'],
                        surface=entry['surface_units'] + entry['surface_core_glue'] + shared['driver'])
        context_tokens = sum(count(json.dumps(v, separators=(',', ':'))) for v in context.values())
        counts[name] = dict(entry=entry, surface_units=units, shared=shared,
            complete_authored_client=complete, surface_over_core=complete['surface'] / complete['core'],
            shared_selected_context=context_tokens,
            plus_context={side: n + context_tokens for side, n in complete.items()},
            plus_provider={side: n + shared['provider'] for side, n in complete.items()},
            all_listed_source_and_context={side: n + context_tokens + shared['provider'] +
                shared['observer'] + shared['oracle'] for side, n in complete.items()},
            generated_core_units=[count(text) for text in emitted],
            generated_core_note='Execution artifact, separately disclosed; not the independent authored Core baseline.')
    study = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    dirty = subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/authoring/operations/staged_count.py'], cwd=ROOT, text=True).strip()
    record = dict(status='preflight' if dirty else 'counted-after-matched-finite-receivers',
        study_revision=study, receiver_source_and_tools=revision, tiktoken=tiktoken.__version__,
        shared_paths=paths, authored_core=BASE + 'client.vive',
        authored_surface=[BASE + stage + '.vive' for stage, _, _ in REPLACEMENTS],
        adapter_replacements=[dict(old=old, new=new) for _, old, new in REPLACEMENTS],
        context=context, counts=counts, minimum_gate_established=False,
        limits=['One existing staged development control; not a strongest-Core or held-out acceptance comparison.',
                'Every authored byte, comment and import is counted; files are tokenized separately.',
                'Both routes still require the same Core driver. Surface additionally needs its retained adapters.',
                'Shared handlers/inspection/cleanup remain in the counted driver; no free prelude or reuse assumption.',
                'Provider source and selected custody context are disclosed equally; neither proves provider behavior.',
                'The selected context covers three stage calls only, not every fixture/helper; their source declarations remain in the counted driver/provider.',
                'Source maps, generated-unit retrieval, envelopes, teaching, repairs, reasoning and model usage are unmeasured.',
                'This is not a single composed Surface program, a binary/runtime comparison or a whole-agent saving.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
