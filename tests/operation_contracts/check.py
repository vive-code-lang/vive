#!/usr/bin/env python3
"""Compare the independent operation model with literal preimplementation traces."""
import argparse
import json
from pathlib import Path
import subprocess

if __package__:
    from .model import MAX_GENERATION, MUTATIONS, Operation
else:
    from model import MAX_GENERATION, MUTATIONS, Operation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORPUS = json.loads((HERE/'histories.json').read_text())


def expected(state):
    return CORPUS['shapes'][state['shape']] | {key: state[key] for key in ('generation', 'value', 'returns')}


def replay(history, mutation=None):
    initial = history['initial']
    operation = Operation(generation=initial['generation'], mutation=mutation)
    assert operation.snapshot() == expected(initial)
    observations = []
    for index, step in enumerate(history['steps']):
        before = operation.snapshot()
        accepted, notice = operation.apply(step['event'], step['args'])
        actual = dict(accepted=accepted, notice=notice, state=operation.snapshot())
        wanted = dict(accepted=step['expected']['accepted'], notice=step['expected']['notice'],
                      state=expected(step['expected']))
        row = dict(history=history['id'], event_index=index, event=step['event'], actual=actual)
        observations.append(row)
        if actual != wanted: return observations, row | dict(expected=wanted)
        if not accepted: assert operation.snapshot() == before
    return observations, None


def qualify():
    assert CORPUS['maximum_generation'] == MAX_GENERATION
    assert set(CORPUS['mutation_requirements']) == MUTATIONS
    assert len(CORPUS['histories']) == 13
    observations = []
    for history in CORPUS['histories']:
        rows, mismatch = replay(history)
        assert mismatch is None, mismatch
        observations.extend(rows)
    assert len(observations) == 93
    # Positive witnesses preclude an oracle that merely rejects every transition.
    assert any(r['event']=='target' and r['actual']['accepted'] for r in observations)
    assert any(r['event']=='write_caller' and r['actual']['accepted'] for r in observations)
    assert any(r['actual']['state']['responsible']=='supervisor-A' for r in observations)
    controls = []
    for mutation in sorted(MUTATIONS):
        for history in CORPUS['histories']:
            _, mismatch = replay(history, mutation)
            if mismatch:
                controls.append(dict(mutation=mutation, detected=True, witness=mismatch)); break
        else: raise AssertionError('Corpus did not detect '+mutation)
    return dict(status='passed-model-only', profile=CORPUS['profile'], freeze_commit='b18e297d',
                histories=13, checkpoints=len(observations), observations=observations, controls=controls,
                limits=['Independent finite model only; no Surface compiler or Core/native/OS adapter executed.',
                        'Quiescence and receipt authenticity are modeled input obligations, not established host facts.',
                        'No liveness, bounded-shutdown, general resource or token/performance proof.'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    report = qualify()
    report['source_revision'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    report['tracked_sources_clean'] = subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2)+'\n')
    print('PASS: 13 histories, 93 checkpoints and 10 policy counterexamples; model only')


if __name__ == '__main__': main()
