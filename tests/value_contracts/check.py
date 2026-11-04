#!/usr/bin/env python3
"""Compare finite policy executions against separately frozen literal answers."""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from .model import execute, POLICIES, MUTATIONS
else:
    from model import execute, POLICIES, MUTATIONS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FREEZE = 'cb4c9c6ac'
CORPUS = json.loads((HERE/'cases.json').read_text())
SOURCES = ['tests/value_contracts/'+name for name in (
    '__init__.py', 'model.py', 'check.py', 'cases.json', 'README.md')]
SOURCES += ['tests/test_value_contracts.py', 'tests/test_value_contracts_cli.py']


class QualificationError(RuntimeError):
    """A missing obligation or wrong observation prevents a passing report."""


def require(condition, message):
    if not condition: raise QualificationError(message)


def canonical(value):
    # Python considers True == 1; a Boolean identity result is not an integer.
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def wanted(case, policy):
    answer = CORPUS['answers'][case['expected'][policy]]
    return answer | {'state': CORPUS['states'][answer['state']]}


def compare(case, policy, mutation=None):
    actual = execute(case['program'], policy, CORPUS['initial'], mutation)
    expected = wanted(case, policy)
    return dict(case=case['id'], policy=policy, actual=actual, expected=expected,
                matches=canonical(actual) == canonical(expected))


def qualify():
    require(set(CORPUS['policies']) == POLICIES, 'policy set changed')
    require(set(CORPUS['required_mutations']) == MUTATIONS, 'mutation set changed')
    require(len(CORPUS['cases']) == len({c['id'] for c in CORPUS['cases']}) == 15, 'case identities changed')
    for case in CORPUS['cases']:
        require(set(case['expected']) == POLICIES, 'missing comparison policy: '+case['id'])
    rows = [compare(case, policy) for case in CORPUS['cases'] for policy in CORPUS['policies']]
    mismatches = [r for r in rows if not r['matches']]
    require(not mismatches, 'baseline mismatch: '+str(mismatches))
    # Admitted reads/loans and external effects prevent a reject-everything model.
    require(sum(r['actual']['accepted'] for r in rows) == 32, 'admission count changed')
    require(any(r['actual']['writes'] for r in rows), 'missing write witness')
    require(any(['read-loan', 101] in r['actual']['observations'] for r in rows), 'missing result-loan witness')
    controls = []
    for mutation in sorted(MUTATIONS):
        bad = [compare(case, policy, mutation) for case in CORPUS['cases'] for policy in CORPUS['policies']]
        witnesses = [r for r in bad if not r['matches']]
        require(witnesses, 'No semantic witness for '+mutation)
        controls.append(dict(mutation=mutation, detected=True, mismatches=len(witnesses), witness=witnesses[0]))
    return dict(status='passed-model-only', profile=CORPUS['profile'], freeze_commit=FREEZE,
                programs=15, policy_comparisons=len(rows), admitted=32, rejected=13,
                observations=rows, controls=controls,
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
    frozen = subprocess.check_output(['git', 'show', FREEZE+':tests/value_contracts/cases.json'], cwd=ROOT)
    if frozen != (HERE/'cases.json').read_bytes(): raise SystemExit('corpus differs from frozen Git source')
    report['corpus_matches_frozen_git'] = True
    report['source_revision'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    committed = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', 'HEAD', '--', *SOURCES],
                                        cwd=ROOT, text=True).splitlines()
    report['source_paths'] = SOURCES
    report['sources_committed_and_clean'] = set(committed) == set(SOURCES) and subprocess.run(
        ['git', 'diff', '--quiet', 'HEAD', '--', *SOURCES], cwd=ROOT).returncode == 0
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        with args.report.open('x') as stream: stream.write(json.dumps(report, indent=2)+'\n')
    print('PASS: 15 programs,45 policy comparisons and11 semantic counterexamples;model only')


if __name__ == '__main__': main()
