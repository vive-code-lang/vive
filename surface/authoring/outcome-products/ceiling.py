#!/usr/bin/env python3
"""Bound fixed-cost-only savings using qualified, unchanged forwarding clients."""
import argparse
import json
from pathlib import Path
import subprocess

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STUDY = HERE.parent/'modules/outcome-reuse'
COUNTS = ROOT/'docs/spec/results/surface-outcome-reuse-selected-counts.json'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    retained = json.loads(COUNTS.read_text())
    sources = {}
    for arm, qualification in retained['arm_qualifications'].items():
        paths = sorted((STUDY/arm).glob('*.vive'))
        for path in paths:
            committed = subprocess.check_output(['git', 'show', qualification['execution_source']+
                ':'+path.relative_to(ROOT).as_posix()], cwd=ROOT)
            assert path.read_bytes() == committed, path
        sources[arm] = paths
    inputs = sorted({p.relative_to(ROOT).as_posix() for p in [
        HERE/'ceiling.py', HERE/'PROTOCOL.md', HERE/'corpus.json', COUNTS,
        *(p for paths in sources.values() for p in paths)]})
    subprocess.check_output(['git', 'ls-files', '--error-unmatch', '--', *inputs], cwd=ROOT)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *inputs], cwd=ROOT).returncode == 0
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    counts = {}
    for name in ('cl100k_base', 'o200k_base'):
        tokenizer = tiktoken.get_encoding(name)
        own = {arm: {p.name:len(tokenizer.encode(p.read_text(), disallowed_special=())) for p in paths}
               for arm, paths in sources.items()}
        bounds = []
        for row in retained['source_counts'][name]:
            n = row['clients']
            for arm, observed in row['arms'].items():
                total = sum(own[arm][Path(path).name] for path in observed['files'])
                assert total == observed['unique_project_tokens'], (name, n, arm)
            core = min(v['unique_project_tokens'] for arm,v in row['arms'].items() if arm.startswith('core-'))
            assert core == row['strongest_core_tokens']
            wrappers = sum(own['surface-modular'][f'client{k}.vive'] for k in range(1,n+1))
            bounds.append(dict(clients=n, unchanged_surface_wrappers=wrappers,
                hypothetical_surface_setup=0, strongest_qualified_core=core,
                optimistic_ratio=wrappers/core, could_reach_source_minimum=wrappers/core<=0.5))
        surface = list(own['surface-modular'][f'client{k}.vive'] for k in range(1,9))
        core = list(own['core-selected-modular'][f'client{k}.vive'] for k in range(1,9))
        assert len(set(surface)) == len(set(core)) == 1
        counts[name] = dict(tokens_by_file=own, fixed_cost_only_bounds=bounds,
            same_family_marginal_ratio=surface[0]/core[0],
            surface_fixed=own['surface-modular']['policy.vive'],
            selected_core_fixed=own['core-selected-modular']['library.vive'])
    report = dict(status='counted-conditional-lower-bound', tokenizer='tiktoken '+tiktoken.__version__,
        counting_provenance=dict(commit=commit, tracked_inputs_clean=True, inputs=inputs),
        qualifications=retained['arm_qualifications'], counts=counts,
        assumptions=['Every Surface policy declaration and body costs zero; forwarding clients stay byte-identical.',
            'Core uses the strongest previously qualified source at each prefix; no extra optimization assumed.',
            'Marginal costs compare the same modular families, never a fit across switching best arms.'],
        limitations=['This optimistic lower bound is not an implementable language or measured candidate.',
            'It rules out fixed-cost-only changes on this forwarding workload, not every outcome mechanism.',
            'Changing call sites, public contracts or the workload needs a separate frozen comparison.',
            'No new execution, whole-agent, runtime or binary-size result.'], minimum_gate_established=False)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    for name,data in counts.items():
        print(name, data['fixed_cost_only_bounds'])


if __name__ == '__main__': main()
