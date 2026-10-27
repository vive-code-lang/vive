#!/usr/bin/env python3
"""Account for complete transition clients after checking their finite evidence."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'scripts'))
from spec_evidence import check_transition_evidence, check_retained_evidence


def read(path):
    return json.loads((ROOT/path).read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    base = 'surface/tests/transitions/'
    cases = read(base+'outcomes/cases.json')['cases']
    prior = read('docs/spec/results/surface-owner-outcomes.json')
    retained = read('docs/spec/results/surface-retained-owner.json')
    extra = read(base+'retained/cases.json')['additional_cases']
    check_transition_evidence(prior, cases, read(base+'outcomes/rejections.json')['cases'])
    check_retained_evidence(retained, cases+extra, read(base+'retained/rejections.json')['cases'],
                            read(base+'retained/guard-cases.json')['cases'])
    files = dict(previous_source=base+'outcomes/program.vive',
                 previous_wrapper=base+'outcomes/library.vive',
                 retained_source=base+'retained/program.vive',
                 retained_wrapper=base+'retained/library.vive',
                 shared_provider='core/design/protocol-obligations/regolith/cursor.vive')
    counts = {}
    for name in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(name)
        tokens = {key: len(encoding.encode((ROOT/path).read_text(), disallowed_special=()))
                  for key, path in files.items()}
        previous = tokens['previous_source'] + tokens['previous_wrapper']
        current = tokens['retained_source'] + tokens['retained_wrapper']
        shared = tokens['shared_provider']
        counts[name] = dict(tokens=tokens, previous_task_source=previous,
                            retained_task_source=current, retained_previous_ratio=current/previous,
                            previous_with_provider=previous+shared,
                            retained_with_provider=current+shared,
                            including_shared_provider_ratio=(current+shared)/(previous+shared))
    report = dict(status='counted-after-finite-behavior-checks',
                  study='retained-input-source-accounting',
                  git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
                  tiktoken=tiktoken.__version__, source_paths=files, counts=counts,
                  common_case_ids=[case['id'] for case in cases],
                  additional_retained_cases=[case['id'] for case in extra],
                  previous_evidence='docs/spec/results/surface-owner-outcomes.json',
                  retained_evidence='docs/spec/results/surface-retained-owner.json',
                  whole_agent_cost='unmeasured', minimum_gate_established=False,
                  limitations=[
                      'Both treatments are Surface clients, not a Surface/direct-Core acceptance comparison.',
                      'The common twenty cases agree; four new retained-refusal cases have no matching prior-client behavior claim.',
                      'Complete authored source and required wrapper bodies count, including comments and declarations.',
                      'The common provider is counted once per treatment in the full-source comparison.',
                      'No full-contract equivalence, held-out authoring gate, binary-size or performance result is established.',
                  ])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
