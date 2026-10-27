#!/usr/bin/env python3
"""Count complete private owner helpers after checking retained behavior evidence."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'scripts'))
from spec_evidence import check_owned_run, check_owner_helper_evidence


def read(path):
    return json.loads((ROOT/path).read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    cases = read('surface/tests/resources/exit-policy.json')['cases']
    helpers = read('docs/spec/results/surface-owner-helpers.json')
    check_owner_helper_evidence(helpers, cases,
        read('surface/tests/resources/helpers/rejections.json')['cases'])
    direct = read('docs/spec/results/surface-owner-direct.json')
    policy = read('docs/spec/results/surface-parameters.json')
    for cc in ('clang', 'gcc'):
        check_owned_run(direct['runs']['direct-'+cc], cases)
        check_owned_run(policy['runs']['parameters-owned-'+cc], cases)
    files = dict(direct='surface/tests/resources/owned/direct.vive',
                 outcome_helpers='surface/tests/parameters/owned.vive',
                 owner_helpers='surface/tests/resources/helpers/program.vive',
                 shared_provider='surface/tests/resources/exit-policy-foreign.vive')
    counts = {}
    for name in ('cl100k_base', 'o200k_base'):
        encoding = tiktoken.get_encoding(name)
        tokens = {key: len(encoding.encode((ROOT/path).read_text(), disallowed_special=()))
                  for key, path in files.items()}
        counts[name] = dict(tokens=tokens,
            owner_direct_ratio=tokens['owner_helpers']/tokens['direct'],
            owner_outcome_helper_ratio=tokens['owner_helpers']/tokens['outcome_helpers'],
            including_provider={key: tokens[key]+tokens['shared_provider']
                                for key in ('direct','outcome_helpers','owner_helpers')})
    report = dict(status='counted-after-finite-behavior-checks',
                  study='private-owner-helper-source-accounting',
                  git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
                  tiktoken=tiktoken.__version__, source_paths=files, counts=counts,
                  case_ids=[case['id'] for case in cases],
                  evidence=['docs/spec/results/surface-owner-direct.json',
                            'docs/spec/results/surface-parameters.json',
                            'docs/spec/results/surface-owner-helpers.json'],
                  minimum_gate_established=False, whole_agent_cost='unmeasured',
                  limitations=[
                      'All treatments are implemented Surface clients, not the Surface/Core acceptance comparison.',
                      'The complete source includes every helper body, prototype, domain and comment.',
                      'The common provider is counted once for each treatment; no hidden helper prelude.',
                      'Finite observations agree on thirteen cases; this is not general equivalence or a held-out authoring study.',
                      'Different execution bases remain in the original evidence; counting source is not a new compiler replay.',
                      'No repeated-use, teaching, tool-traffic, repair-cost, runtime or binary-size result is established.',
                  ])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(counts, indent=2))


if __name__ == '__main__':
    main()
