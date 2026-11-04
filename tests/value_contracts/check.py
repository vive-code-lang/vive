#!/usr/bin/env python3
"""Compare finite policy executions against separately frozen literal answers."""
import argparse
import json
import platform
from pathlib import Path
import subprocess
import sys

if __package__:
    from .model import execute, POLICIES, MUTATIONS
else:
    from model import execute, POLICIES, MUTATIONS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FREEZE = 'cb4c9c6ac'
HOLDOUT_FREEZE = 'e97a869af'
CORPUS = json.loads((HERE/'cases.json').read_text())
HOLDOUT = json.loads((HERE/'holdouts.json').read_text())
HOLDOUT = HOLDOUT | {'initial': CORPUS['initial'],
                     'answers': CORPUS['answers'] | HOLDOUT['answers'],
                     'states': CORPUS['states'] | HOLDOUT['states']}
SOURCES = ['tests/value_contracts/'+name for name in (
    '__init__.py', 'model.py', 'check.py', 'cases.json', 'holdouts.json', 'README.md')]
SOURCES += ['tests/test_value_contracts.py', 'tests/test_value_contracts_cli.py']


class QualificationError(RuntimeError):
    """A missing obligation or wrong observation prevents a passing report."""


def require(condition, message):
    if not condition: raise QualificationError(message)


def canonical(value):
    # Python considers True == 1; a Boolean identity result is not an integer.
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def wanted(case, policy, corpus):
    answer = corpus['answers'][case['expected'][policy]]
    return answer | {'state': corpus['states'][answer['state']]}


def compare(case, policy, mutation=None, *, corpus=CORPUS):
    actual = execute(case['program'], policy, corpus['initial'], mutation)
    expected = wanted(case, policy, corpus)
    return dict(case=case['id'], policy=policy, actual=actual, expected=expected,
                matches=canonical(actual) == canonical(expected))


def qualify_group(corpus, programs, admitted):
    require(set(corpus['policies']) == POLICIES, 'policy set changed')
    require(len(corpus['cases']) == len({c['id'] for c in corpus['cases']}) == programs, 'case identities changed')
    for case in corpus['cases']:
        require(set(case['expected']) == POLICIES, 'missing comparison policy: '+case['id'])
    rows = [compare(case, policy, corpus=corpus) for case in corpus['cases'] for policy in corpus['policies']]
    mismatches = [r for r in rows if not r['matches']]
    require(not mismatches, 'baseline mismatch: '+str(mismatches))
    require(sum(r['actual']['accepted'] for r in rows) == admitted, 'admission count changed')
    controls = []
    for mutation in sorted(corpus['required_mutations']):
        bad = [compare(case, policy, mutation, corpus=corpus) for case in corpus['cases'] for policy in corpus['policies']]
        witnesses = [r for r in bad if not r['matches']]
        require(witnesses, 'No semantic witness for '+mutation)
        controls.append(dict(mutation=mutation, detected=True, mismatches=len(witnesses), witness=witnesses[0]))
    return dict(profile=corpus['profile'], programs=programs, policy_comparisons=len(rows),
                admitted=admitted, rejected=len(rows)-admitted, observations=rows, controls=controls)


def qualify():
    required = set(CORPUS['required_mutations']) | set(HOLDOUT['required_mutations'])
    require(required == MUTATIONS, 'mutation set changed')
    baseline = qualify_group(CORPUS, 15, 32)
    holdouts = qualify_group(HOLDOUT, 2, 5)
    # Admitted reads/loans and external effects prevent a reject-everything model.
    require(any(r['actual']['writes'] for r in baseline['observations']), 'missing write witness')
    require(any(['read-loan', 101] in r['actual']['observations'] for r in baseline['observations']), 'missing result-loan witness')
    return baseline | dict(status='passed-model-only', freeze_commit=FREEZE,
                post_model_holdouts=holdouts | {'freeze_commit': HOLDOUT_FREEZE},
                total_programs=17, total_policy_comparisons=51, total_targeted_faults=13,
                limits=['Independent prospective finite model, not current Vive compiler admission or a new default.',
                        'No Core/native execution, inference, pinning/duty/concurrency coverage or physical no-copy proof.',
                        'Policies intentionally differ semantically; not an equivalent-contract performance comparison.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    # Do not overwrite a prior qualification receipt, even if this run fails.
    if args.report and args.report.exists(): parser.error('report already exists')
    report = qualify()
    for name, freeze in [('cases.json', FREEZE), ('holdouts.json', HOLDOUT_FREEZE)]:
        frozen = subprocess.check_output(['git', 'show', freeze+':tests/value_contracts/'+name], cwd=ROOT)
        if frozen != (HERE/name).read_bytes(): raise SystemExit(name+' differs from frozen Git source')
    report['corpus_matches_frozen_git'] = True
    report['python'] = dict(version=platform.python_version(),
                            implementation=platform.python_implementation(), optimize=sys.flags.optimize)
    report['source_revision'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    committed = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', 'HEAD', '--', *SOURCES],
                                        cwd=ROOT, text=True).splitlines()
    report['source_paths'] = SOURCES
    report['sources_committed_and_clean'] = set(committed) == set(SOURCES) and subprocess.run(
        ['git', 'diff', '--quiet', 'HEAD', '--', *SOURCES], cwd=ROOT).returncode == 0
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        with args.report.open('x') as stream: stream.write(json.dumps(report, indent=2)+'\n')
    print('PASS: 45 baseline +6 post-model comparisons;11 baseline +2 additional faults;model only')


if __name__ == '__main__': main()
