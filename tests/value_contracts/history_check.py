"""Shared finite-history qualification; independent of either compiler/model.

Only literal corpus shapes supply expected states. Model exceptions propagate;
they never qualify as semantic counterexamples. No decisive check uses assert.
"""
import json
import platform
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


class QualificationError(RuntimeError):
    pass


def require(condition, message):
    if not condition: raise QualificationError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def state(corpus, shape):
    fields = corpus['snapshot_fields']
    values = corpus['shapes'][shape]
    require(len(fields) == len(values), 'shape width: '+shape)
    return dict(zip(fields, values))


def replay(corpus, history, factory, mutation=None):
    model = factory(history, mutation)
    before = state(corpus, history['initial'])
    actual = model.snapshot()
    if canonical(actual) != canonical(before):
        return [], dict(history=history['id'], step='initial', actual=actual, expected=before)
    rows = []
    for index, (instruction, admitted, reason, value, shape) in enumerate(history['steps']):
        expected_state = state(corpus, shape)
        require(type(admitted) is bool, 'non-Boolean admission')
        if not admitted:
            require(canonical(before) == canonical(expected_state), 'non-atomic refusal in corpus')
        expected = dict(admitted=admitted, reason=reason, value=value, state=expected_state)
        actual = model.apply(instruction) | {'state': model.snapshot()}
        row = dict(history=history['id'], step=index, instruction=instruction, actual=actual)
        rows.append(row)
        if canonical(actual) != canonical(expected): return rows, row | {'expected': expected}
        before = expected_state
    return rows, None


def qualify(corpus, factory, mutations, *, histories, checkpoints):
    require(len(corpus['histories']) == len({h['id'] for h in corpus['histories']}) == histories,
            'history identities changed')
    require(len(corpus['required_mutations']) == len(set(corpus['required_mutations'])), 'duplicate mutations')
    require(set(corpus['required_mutations']) == mutations, 'mutation coverage changed')
    observations = []
    for history in corpus['histories']:
        rows, mismatch = replay(corpus, history, factory)
        require(mismatch is None, 'baseline mismatch: '+str(mismatch))
        observations.extend(rows)
    require(len(observations) == checkpoints, 'checkpoint count changed')
    require(any(r['actual']['admitted'] for r in observations), 'no positive witness')
    require(any(not r['actual']['admitted'] for r in observations), 'no refusal witness')
    require(any(r['actual']['value'] is not None for r in observations), 'no observation witness')
    controls = []
    for mutation in sorted(mutations):
        for history in corpus['histories']:
            _, mismatch = replay(corpus, history, factory, mutation)
            if mismatch:
                controls.append(dict(mutation=mutation, detected=True, witness=mismatch)); break
        else: raise QualificationError('no semantic witness: '+mutation)
    return dict(status='passed-model-only', profile=corpus['profile'], histories=histories,
                initial_snapshots=histories, checkpoints=checkpoints,
                admitted=sum(r['actual']['admitted'] for r in observations),
                refused=sum(not r['actual']['admitted'] for r in observations),
                observations=observations, controls=controls,
                limits=['Prospective finite logical model,not current Vive syntax,admission or a chosen default.',
                        'No Core/native/OS execution,inference,soundness,no-copy,performance or token-efficiency proof.',
                        'Mutants are targeted faults,not complete alternative semantics;exceptions are tool failures.'])


def retain(report, *, corpus_path, freeze, sources, destination, extra_fixtures=()):
    relative = corpus_path.relative_to(ROOT).as_posix()
    frozen = subprocess.check_output(['git', 'show', freeze+':'+relative], cwd=ROOT)
    require(frozen == corpus_path.read_bytes(), 'corpus differs from frozen Git source')
    extra = []
    for path, revision in extra_fixtures:
        name = path.relative_to(ROOT).as_posix()
        data = subprocess.check_output(['git', 'show', revision+':'+name], cwd=ROOT)
        require(data == path.read_bytes(), 'additional corpus differs from frozen Git source')
        extra.append(dict(path=name, freeze_commit=revision, matches_frozen_git=True))
    committed = subprocess.check_output(['git', 'ls-tree', '-r', '--name-only', 'HEAD', '--', *sources],
                                        cwd=ROOT, text=True).splitlines()
    report = report | dict(freeze_commit=freeze, corpus_matches_frozen_git=True, additional_frozen_corpora=extra,
        source_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_paths=sources, sources_committed_and_clean=set(committed) == set(sources) and
        subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *sources], cwd=ROOT).returncode == 0,
        python=dict(version=platform.python_version(), implementation=platform.python_implementation(),
                    optimize=sys.flags.optimize))
    if destination:
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open('x') as stream: stream.write(json.dumps(report, indent=2)+'\n')
    return report
