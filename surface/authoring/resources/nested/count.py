#!/usr/bin/env python3
"""Count qualified complete clients; never use emitted Core as an authoring baseline."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken
from evidence import validate, validate_inferred, validate_compact, validate_helper

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'scripts'))
from spec_evidence import check_nested_run


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--inferred', action='store_true', help='include the qualified private-inference follow-up')
    parser.add_argument('--compact-core', action='store_true', help='include the later reviewed Core denominator')
    parser.add_argument('--helper-core', action='store_true', help='include the qualified checked-close Core helper')
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    def read(path):
        return json.loads((ROOT/path).read_text())
    evidence_path = 'docs/spec/results/surface-nested-authoring.json'
    evidence = read(evidence_path)
    validate(evidence)
    original = read('docs/spec/results/surface-nested-owners.json')
    cases = read('surface/tests/resources/nested/cases.json')['cases']
    refusals = read('surface/tests/resources/nested/rejections.json')['cases']
    for run in original['runs']['base'].values():
        check_nested_run(run, cases, refusals, 'c546abb')
    paths = dict(original_surface='surface/tests/resources/nested/program.vive',
                 minimal_surface='surface/authoring/resources/nested/minimal.vive',
                 handwritten_core='surface/authoring/resources/nested/core.vive',
                 shared_provider='surface/tests/resources/nested/library.vive')
    inferred = None
    if args.inferred:
        inferred = read('docs/spec/results/surface-nested-inferred.json')
        validate_inferred(inferred)
        paths['inferred_surface'] = 'surface/authoring/resources/nested/inferred.vive'
    compact = None
    if args.compact_core:
        compact = read('docs/spec/results/surface-nested-compact-core.json')
        validate_compact(compact)
        paths['reviewed_core'] = 'surface/authoring/resources/nested/core-compact.vive'
    helper = None
    if args.helper_core:
        helper = read('docs/spec/results/surface-nested-helper-core.json')
        validate_helper(helper)
        paths['helper_core'] = 'surface/authoring/resources/nested/core-helper.vive'
    treatments = [name for name in paths if name.endswith('_surface')]
    # Qualification belongs to the exact counted source, not merely a prior pass label.
    for name,path in paths.items():
        qualification = {'reviewed_core':compact, 'helper_core':helper, 'inferred_surface':inferred}.get(name, evidence)
        bases = [qualification['execution_source']]
        if name in ('original_surface','shared_provider'):
            bases += [r['git_base'] for r in original['runs']['base'].values()]
        for base in bases:
            committed = subprocess.check_output(['git','show',base+':'+path],cwd=ROOT,text=True)
            assert committed == (ROOT/path).read_text(), f'counted source changed since qualification: {path}'
    counts = {}
    for name in ('cl100k_base','o200k_base'):
        tokenizer = tiktoken.get_encoding(name)
        tokens = {key:len(tokenizer.encode((ROOT/path).read_text(),disallowed_special=()))
                  for key,path in paths.items()}
        core, provider = tokens['handwritten_core'],tokens['shared_provider']
        counts[name] = dict(tokens=tokens,
            surface_core_ratio={k:tokens[k]/core for k in treatments},
            provider_inclusive_ratio={k:(tokens[k]+provider)/(core+provider)
                                      for k in treatments},
            provider_inclusive_tokens={k:v+provider for k,v in tokens.items() if k!='shared_provider'})
        if compact:
            counts[name].update(surface_reviewed_core_ratio={k:tokens[k]/tokens['reviewed_core'] for k in treatments},
                reviewed_provider_inclusive_ratio={k:(tokens[k]+provider)/(tokens['reviewed_core']+provider) for k in treatments})
        if helper:
            counts[name].update(surface_helper_core_ratio={k:tokens[k]/tokens['helper_core'] for k in treatments},
                helper_provider_inclusive_ratio={k:(tokens[k]+provider)/(tokens['helper_core']+provider) for k in treatments})
    report = dict(status='counted-after-finite-behavior-checks', git_base=git('rev-parse','HEAD'),
        study='two-owner-source-diagnostic', source_paths=paths, tiktoken=tiktoken.__version__,
        evidence=[evidence_path,'docs/spec/results/surface-nested-owners.json'],counts=counts,
        case_ids=[c['id'] for c in cases],minimum_gate_established=False,held_out=False,
        whole_agent_cost='unmeasured',limitations=[
            'One visible development task with 42 literal histories; no universal equivalence or S3 acceptance.',
            'Complete source, comments, contracts and combiner bodies are counted; no generated Core denominator.',
            'Both simplified clients merge equivalent branches and omit the original statically false loop/helper.',
            'Shared provider setup is included once per treatment; no uncounted prelude or unlimited amortization.',
            'Historical original Surface and current treatments retain distinct execution/tool revisions.',
            'Teaching, queries, diagnostics, repairs, runtime performance and complete binary size are unmeasured.'])
    if compact:
        report['evidence'].append('docs/spec/results/surface-nested-compact-core.json')
    if inferred:
        report['evidence'].append('docs/spec/results/surface-nested-inferred.json')
    if helper:
        report['evidence'].append('docs/spec/results/surface-nested-helper-core.json')
    inputs = sorted(set([*paths.values(), *report['evidence'],
        'surface/authoring/resources/nested/count.py',
        'surface/authoring/resources/nested/evidence.py', 'scripts/spec_evidence.py',
        'surface/tests/resources/nested/cases.json',
        'surface/tests/resources/nested/rejections.json']))
    subprocess.check_output(['git','ls-files','--error-unmatch','--',*inputs],cwd=ROOT)
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*inputs],cwd=ROOT).returncode == 0, \
        'commit counting tools and inputs before recording reproducible counts'
    report['counting_provenance'] = dict(commit=git('rev-parse','HEAD'),
        tracked_inputs_clean=True, inputs=inputs,
        selection=dict(inferred=args.inferred, compact_core=args.compact_core, helper_core=args.helper_core),
        scope='Counting tools and listed inputs only; execution revisions remain in their original records.')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts,indent=2))


if __name__=='__main__':main()
