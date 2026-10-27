#!/usr/bin/env python3
"""Count unimplemented forwarding declarations and the fair existing controls."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OLD = HERE.parent/'outcome-reuse'
COUNTS = ROOT/'docs/spec/results/surface-outcome-reuse-selected-counts.json'
sys.path.insert(0, str(ROOT))
from surface.compiler.frontend import Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    recorded = json.loads(COUNTS.read_text())
    sources = {}
    for arm, qualification in recorded['arm_qualifications'].items():
        sources[arm] = sorted((OLD/arm).glob('*.vive'))
        for path in sources[arm]:
            assert path.read_bytes() == subprocess.check_output(['git', 'show',
                qualification['execution_source']+':'+path.relative_to(ROOT).as_posix()], cwd=ROOT)
    policy = OLD/'surface-modular/policy.vive'
    assert (HERE/'explicit-direct/policy.vive').read_bytes() == policy.read_bytes()
    inputs = sorted({p.relative_to(ROOT).as_posix() for p in [
        HERE/'screen.py', HERE/'PROTOCOL.md', COUNTS, *HERE.glob('*/*.txt'),
        *HERE.glob('*/*.vive'), *(p for paths in sources.values() for p in paths),
        *(ROOT/'surface/compiler').glob('*.py')]})
    subprocess.check_output(['git', 'ls-files', '--error-unmatch', '--', *inputs], cwd=ROOT)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *inputs], cwd=ROOT).returncode == 0
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    comparisons = []
    for n in range(1,9):
        previous = load(OLD/'surface-modular'/f'client{n}.vive')
        direct = load(HERE/'explicit-direct'/f'client{n}.vive')
        assert previous.api() == direct.api()
        for strategy, emit in [('inline', lambda c:Emitter(c).program_export('run')[0]),
                               ('shared', lambda c:emit_shared(c, 'run')[0])]:
            assert emit(previous) == emit(direct)
            comparisons.append(dict(client=n, strategy=strategy, api_equal=True, emitted_core_equal=True))
    counts = {}
    for name in ('cl100k_base','o200k_base'):
        tokenizer = tiktoken.get_encoding(name)
        def tokens(path): return len(tokenizer.encode(path.read_text(), disallowed_special=()))
        setup = tokens(policy)
        own = {arm:{p.name:tokens(p) for p in paths} for arm, paths in sources.items()}
        candidates = {arm:[tokens(HERE/arm/f'client{n}.{suffix}') for n in range(1,9)]
                      for arm,suffix in [('qualified-name','txt'),('direct-name','txt'),('explicit-direct','vive')]}
        rows = []
        for recorded_row in recorded['source_counts'][name]:
            n = recorded_row['clients']
            for arm, observation in recorded_row['arms'].items():
                assert sum(own[arm][Path(p).name] for p in observation['files']) == observation['unique_project_tokens']
            core = min(v['unique_project_tokens'] for arm,v in recorded_row['arms'].items() if arm.startswith('core-'))
            totals = {arm:setup+sum(values[:n]) for arm,values in candidates.items()}
            explicit = min(totals['explicit-direct'],
                recorded_row['arms']['surface-flat']['unique_project_tokens'],
                recorded_row['arms']['surface-modular']['unique_project_tokens'])
            rows.append(dict(clients=n, shared_policy_tokens=setup, strongest_qualified_core=core,
                strongest_explicit_surface=explicit, source_tokens=totals,
                candidate_core_ratios={a:totals[a]/core for a in ('qualified-name','direct-name')},
                candidate_explicit_ratios={a:totals[a]/explicit for a in ('qualified-name','direct-name')}))
        counts[name] = dict(per_client_tokens=candidates, prefixes=rows)
    report = dict(status='unimplemented-source-screen', implementation='not-written',
        counting_provenance=dict(commit=commit, tracked_inputs_clean=True, inputs=inputs),
        tokenizer='tiktoken '+tiktoken.__version__, qualifications=recorded['arm_qualifications'],
        existing_wrapper_comparisons=comparisons, counts=counts, minimum_gate_established=False,
        limitations=['Proposed forwarding declarations have not been parsed, checked or executed.',
            'Existing direct-import wrappers alone have equal APIs/emitted Core; not fresh native runs.',
            'All source and shared policy count; teaching, schemas, context, edits and repairs remain unmeasured.',
            'Visible diagnostic workload, not held-out behavior, whole-agent efficiency or language-wide success.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    for name,data in counts.items(): print(name, json.dumps(data['prefixes']))


if __name__ == '__main__': main()
