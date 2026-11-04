"""Check retained runtime/mutation receipts against authored literal oracles.

These checks use exceptions so Python optimization cannot erase observations.
They validate finite receipts; they cannot authenticate an external execution.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODES = ('O0', 'O2', 'sanitized')
PLACEMENTS = ('left', 'right')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def load(name):
    return json.loads((HERE/name).read_text())


def receipts(data):
    require(data['status'] == 'passed', 'incomplete or failed receipt')
    commands = {row['label']: row for row in data['commands']}
    require(len(commands) == len(data['commands']), 'duplicate command label')
    for row in commands.values():
        require('outcome' not in row and type(row['returncode']) is int, 'unfinished command')
    return commands


def validate_runtime(data):
    commands = receipts(data)
    for label, row in commands.items():
        denied = label.endswith(('-none-grant', '-wrong-grant'))
        require(row['returncode'] == (1 if denied else 0), 'unexpected command result: '+label)
        if denied:
            require('requires host trust' in row['stderr'], 'wrong authority refusal')
        if label.endswith('-sanitized-build'):
            require(row['argv'][2:8] == ['-O1', '-g', '-fsanitize=address,undefined',
                '-fno-sanitize-recover=all', '-fno-omit-frame-pointer', '-Werror=implicit-function-declaration'],
                'missing sanitizer configuration')
    cases = [c for c in load('cases.json')['cases'] if c['candidate']['status'] == 'checked']
    cases += load('ordering.json')['cases']
    cases += [c for c in load('additions.json')['cases'] if c['candidate']['status'] == 'checked']
    controls = load('runtime-controls.json')
    cases += [dict(id='null-empty', source=controls['null_empty']['source'],
                   observations=controls['null_empty']['observations'])]
    subjects = {c['id']+'-'+strategy: (c['observations'], False)
                for c in cases for strategy in ('inline', 'shared')}
    sources = {c['id']+'-'+strategy: c['source'] for c in cases for strategy in ('inline', 'shared')}
    for entry in {r['entry'] for r in controls['manual_cases']}:
        subjects[entry] = ([r for r in controls['manual_cases'] if r['entry'] == entry], True)
    artifacts = {row['subject']: row for row in data['artifacts']}
    require(len(artifacts) == len(data['artifacts']) == 46 and set(artifacts) == set(sources),
            'missing or duplicate Source artifact')
    for label, source in sources.items():
        same(artifacts[label]['source'], source, 'changed Source corpus')
        require(bool(artifacts[label]['core_native']) and bool(artifacts[label]['core_reference']), 'missing Core product')
    reference = {row['subject']: row for row in data['reference']}
    require(len(reference) == len(data['reference']) == len(subjects) and set(reference) == set(subjects),
            'missing or duplicate Reference subject')
    expected_native = {}
    counts = {False: 0, True: 0}
    for label, (rows, manual) in subjects.items():
        row = reference[label]
        same(row['manual'], manual, 'manual/Source provenance changed')
        expected_inputs = [dict(bytes=list(bytes.fromhex(r['hex'])), inputs=r['inputs'],
                                ok=r['ok'], words=r['words']) for r in rows]
        same(row['cases'], expected_inputs, 'changed independent Reference input')
        expected = dict(cases=len(rows), accepted=sum(r['ok'] for r in rows),
                        refused=sum(not r['ok'] for r in rows), unchanged_memory=len(rows), allocations=0)
        same(row['observed'], expected, 'wrong Reference receipt')
        same(json.loads(commands[label+'-reference']['stdout']), expected, 'Reference command/summary disagree')
        counts[manual] += len(rows)
        for mode in MODES:
            for placement in PLACEMENTS:
                for case in rows:
                    key = label, mode, placement, case['id']
                    answer = dict(ok=case['ok'], words=case['words'], trace=case.get('trace', []))
                    expected_native[key] = dict(manual=manual, observed=answer)
                    same(json.loads(commands['-'.join(key)]['stdout']), answer, 'native command differs from literal oracle')
    native = {(r['subject'], r['mode'], r['placement'], r['case']):
              dict(manual=r['manual'], observed=r['observed']) for r in data['native']}
    require(len(native) == len(data['native']), 'duplicate native observation')
    same(sorted(native.items()), sorted(expected_native.items()), 'missing or wrong native observation')
    same([data['reference_observations'], data['manual_reference_observations']], [counts[False], counts[True]],
         'Reference count mismatch')
    same([data['native_observations'], data['manual_native_observations']], [6*counts[False], 6*counts[True]],
         'native count mismatch')
    nulls = [r for label, r in commands.items() if label.endswith('-null')]
    require(len(nulls) == data['null_observations'] == 6, 'missing NULL+empty check')
    for row in nulls:
        same(json.loads(row['stdout']), controls['null_empty']['native_null_input'], 'wrong NULL+empty result')
    require(data['authority_refusals'] == 32 and data['core_admissions'] == 93 and data['provider_admissions'] == 3,
            'admission or authority count mismatch')
    return dict(source_reference=counts[False], source_native=6*counts[False],
                manual_reference=counts[True], manual_native=6*counts[True], nulls=len(nulls))


def validate_mutations(data):
    commands = receipts(data)
    require(all(r['returncode'] == 0 for r in commands.values()), 'tool failure is not a mutation witness')
    controls = {r['id']: r for r in data['controls']}
    require(len(controls) == len(data['controls']) == 3, 'missing mutation control')
    predictions = {
        'strip-helper-window': (dict(ok=True, words=[1,32]), dict(ok=True, words=[1,16])),
        'relax-ignored-success-guard': (dict(ok=False, words=[]), dict(ok=True, words=[1]))}
    for label, (original, changed) in predictions.items():
        row = controls[label]
        same(row['expected'], original, 'changed original mutation oracle')
        same(row['reference'], changed, 'wrong Reference mutant observation')
        same(row['native'], changed | dict(trace=[]), 'wrong native mutant observation')
        same(row['detected'], True, 'missing mutation detection')
        require(commands[label+'-admit']['stdout'].startswith('checked '), 'mutant was not admitted')
    row = controls['late-argument-before-window']
    same(row['reference_unchanged'], True, 'trace-only control changed Reference values')
    same(row['expected'], dict(ok=True, words=[1,1], trace=[1,2,9]), 'changed ordering oracle')
    same(row['native'], dict(ok=True, words=[1,1], trace=[2,1,9]), 'not the exact trace-only witness')
    for label in ('reference-source-admit', 'native-source-admit'):
        require(commands[label]['stdout'].startswith('checked '), 'Source edit was not admitted')
    return dict(core_counterexamples=2, trace_only_source_edits=1)
