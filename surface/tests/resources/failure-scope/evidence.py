"""Retain actual receipts; reconstruct views and reject incomplete qualification."""
from collections import defaultdict
from copy import deepcopy
import json
import re

from .check import BAD, NATIVE_SCOPE, admission_corpus, corpus, native, profile_contract, reference


def custody_checked(report):
    """Read the validation actually recorded by each compiler."""
    if 'ownership_checked' in report:
        assert 'ordinary_custody_rechecked' not in report
        assert report['failure_sites'] == len(report['failures'])
        return report['ownership_checked'] is True
    return report['ordinary_custody_rechecked'] is True


def receipts(data):
    result = {}
    for original in data['commands']:
        row = deepcopy(original)
        assert row['label'] not in result
        if 'stdout_receipt' in row:
            assert row['label'].endswith('-declarations') and 'stdout' not in row
            prior = result[row['stdout_receipt']]
            assert prior['label'].endswith('-declarations')
            row['stdout'] = prior['stdout']
        result[row['label']] = row
    return result


def archive(report):
    return _archive(report, 'failure-scope-receipts-v1', validate)


def archive_admission(report):
    return _archive(report, 'failure-scope-admission-neighbors-v1', validate_admission)


def archive_normal(report):
    return _archive(report, 'failure-scope-normal-cli-v1', validate_normal)


def validate_normal(data):
    assert data['format'] == 'failure-scope-normal-cli-v1'
    assert data['qualification_route'] == 'normal-cli-v1'
    profile = data.get('source_suite', 'original')
    assert profile in ('original', 'admission-neighbors')
    _validate(data, profile, normal=True)


def archive_temporary(report):
    return _archive(report, 'failure-scope-temporary-words-v1', validate_temporary)


def validate_temporary(data):
    assert data['format'] == 'failure-scope-temporary-words-v1'
    assert data['qualification_route'] == 'temporary-words-v1'
    assert data['experimental_emission'] is True and not data.get('lazy_locals',False)
    assert not data.get('omit_scratch_drops', False)
    profile = data.get('source_suite', 'original')
    assert profile in ('original', 'admission-neighbors')
    _validate(data, profile, normal=True, temporary=True)


def archive_lazy(report):
    return _archive(report, 'failure-scope-lazy-scalar-v1', validate_lazy)


def validate_lazy(data):
    assert data['format'] == 'failure-scope-lazy-scalar-v1'
    assert data['qualification_route'] == 'lazy-scalar-v1'
    assert data['experimental_emission'] is True and data['lazy_locals'] is True
    assert not data.get('omit_scratch_drops', False)
    profile=data.get('source_suite','original')
    assert profile in ('original','admission-neighbors')
    _validate(data,profile,normal=True,temporary=True,lazy=True)


def archive_terminal(report):
    return _archive(report, 'failure-scope-terminal-scalar-v1', validate_terminal)


def validate_terminal(data):
    assert data['format'] == 'failure-scope-terminal-scalar-v1'
    assert data['qualification_route'] == 'terminal-scalar-v1'
    assert data['experimental_emission'] is True and data['omit_scratch_drops'] is True
    assert not data.get('lazy_locals', False)
    profile = data.get('source_suite', 'original')
    assert profile in ('original', 'admission-neighbors')
    _validate(data, profile, normal=True, temporary=True, terminal=True)


def _archive(report, format_name, validator):
    data = deepcopy(report)
    data['format'] = format_name
    commands = receipts(data)
    for row in data['runs']:
        prefix = row['subject'] + '-' + row['strategy'] + '-'
        if row['receiver'] == 'native':
            label = prefix + row['provider'] + '-' + row['mode'] + '-run'
            decoded = [native.decode(line) for line in commands[label]['stdout'].splitlines()]
        else:
            label = prefix + row['environment'] + '-reference'
            decoded = [reference.decode_reference(line) for line in commands[label]['stdout'].splitlines()]
        assert row.pop('observations') == decoded
        row['receipt'] = label
    seen = {}
    for row in data['commands']:
        if row['label'].endswith('-declarations'):
            text = row['stdout']
            if text in seen:
                row['stdout_receipt'] = seen[text]
                del row['stdout']
            else:
                seen[text] = row['label']
    validator(data)
    return data


def validate(data):
    assert data['format'] == 'failure-scope-receipts-v1'
    assert 'source_suite' not in data
    _validate(data, 'original')


def validate_admission(data):
    assert data['format'] == 'failure-scope-admission-neighbors-v1'
    assert data['source_suite'] == 'admission-neighbors'
    _validate(data, 'admission-neighbors')


def _validate(data, profile, normal=False, temporary=False, lazy=False, terminal=False):
    contract = profile_contract(profile)
    current_public = normal or data.get('surface_frontend') == 'lean'
    assert data['status'] == 'passed' and data['working_changes'] == []
    assert data['source_revision'] == data['core_tools_built_from']
    assert re.fullmatch('[0-9a-f]{40}', data['source_revision'])
    assert data['public_admission'] is normal
    scope = ('Experimental temporary-word emitter with normal source admission; unchanged independent resource histories; no default-emitter or deployment claim.'
             if temporary else 'Normal CLI qualification against frozen policy histories; finite evidence only.' if normal else NATIVE_SCOPE if current_public else contract['scope'])
    assert data['scope'] == scope
    if not temporary:
        assert not data.get('experimental_emission', False)
    assert data['oracle_freezes'] == dict(original='5372a473', keep='cdf7bb2c', malformed='ca73fe1b')
    assert data['native_observations'] == contract['native'] and data['reference_observations'] == contract['reference']
    assert data['admitted_source_forms'] == contract['admitted'] and data['normal_source_refusals'] == (contract['refused'] if current_public else contract['normal'])
    assert data['isolated_source_refusals'] == contract['refused'] and data['retained_owner_source_refusals'] == 1
    commands = receipts(data)
    assert all(c.get('outcome') != 'timeout' for c in commands.values())
    policies, forms = corpus() if profile == 'original' else admission_corpus()
    expected_refusals = ({name + '-normal-check' for name,f in forms.items() if f['admission']=='refuse'}
                         if current_public else {name + '-normal-refusal' for name in forms})
    expected_refusals |= {name + '-isolated-check' for name, form in forms.items()
                         if form['admission'] == 'refuse'}
    expected_refusals.add('retained-owner-isolated-refusal')
    for label, command in commands.items():
        assert command['exit_code'] == (2 if label in expected_refusals else 0)
        if current_public and label.endswith('-normal-check') and label in expected_refusals:
            assert not command['stdout'] and json.loads(command['stderr'])['status']=='rejected'
        elif label.endswith('-normal-refusal'):
            assert not command['stdout']
            diagnostic = json.loads(command['stderr'])
            assert diagnostic['status'] == 'rejected'
            assert diagnostic['diagnostic']['code'] == 'S_UNSUPPORTED'
            assert diagnostic['diagnostic']['message'] == 'statement is outside scalar-0'
        else:
            assert not command['stderr']
    checked = {row['id']: row for row in data['source_checks']}
    assert len(checked) == len(data['source_checks']) == contract['normal'] and checked.keys() == forms.keys()
    helper = '$VIVE_ROOT/surface/tests/resources/failure-scope/emit.py'
    for name, form in forms.items():
        public = commands[name + ('-normal-check' if current_public else '-normal-refusal')]
        isolated = commands[name + '-isolated-check']
        assert public['argv'][:3] == ['$VIVE_ROOT/surface/vive', 'check', '$RUNS/clients/' + name + '.vive']
        assert isolated['argv'][1:3] == [helper, '$RUNS/clients/' + name + '.vive']
        if current_public:
            value=json.loads(public['stdout'] if form['admission']=='admit' else public['stderr'])
            assert checked[name]['normal']==value
            if form['admission']=='refuse':
                expected='S_IMPORT' if name=='unresolved-import' else checked[name]['isolated']['diagnostic']['code']
                assert value['diagnostic']['code']==expected
        else:
            assert checked[name]['normal'] == json.loads(public['stderr'])['diagnostic']
        result = json.loads(isolated['stdout'])
        assert result == checked[name]['isolated']
        assert result['status'] == ('checked-experimental' if form['admission'] == 'admit' else 'rejected')
        if form.get('diagnostic'):
            assert result['diagnostic']['code'] == form['diagnostic']
        if form['admission'] == 'admit':
            assert custody_checked(result['report']) and result['report']['public_admission'] is False
    retained = json.loads(commands['retained-owner-isolated-refusal']['stdout'])
    assert retained == data['retained_owner_refusal']
    assert retained['diagnostic']['code'] == 'S_LIBRARY' and 'occupancy' in retained['diagnostic']['message']
    owner = next(p for p in json.loads(commands['retained/provider.vive-declarations']['stdout'])['procedures']
                 if p['name'] == 'take_choice')['formals'][0]
    assert owner['entry'] and not owner['ok'] and owner['err']
    subjects = {(name, strategy): form['policy'] for name, form in forms.items() if form['admission'] == 'admit'
                for strategy in ('inline', 'shared')}
    subjects.update({('manual-' + policy, 'core'): policy for policy in policies})
    expected_runs = {}
    for (subject, strategy), policy in subjects.items():
        native_groups, ref_groups = defaultdict(list), defaultdict(list)
        for case in policies[policy]:
            bad = case.get('provider_variant') == BAD
            native_groups[BAD if bad else 'original'].append(case)
            model = deepcopy(case)
            if bad:
                model['provider_variant'] = 'original'
            world = '-'.join(map(str, reference.environment(model))) + ('-bad-error' if bad else '')
            ref_groups[world].append(case)
        for variant, cases in native_groups.items():
            for mode in native.MODES:
                label = subject + '-' + strategy + '-' + variant + '-' + mode + '-run'
                expected_runs[label] = ('native', subject, strategy, variant, mode, cases)
        for world, cases in ref_groups.items():
            label = subject + '-' + strategy + '-' + world + '-reference'
            expected_runs[label] = ('reference', subject, strategy, world, None, cases)
    seen, counts = set(), defaultdict(int)
    for row in data['runs']:
        label = row['receipt']
        assert label in expected_runs and label not in seen
        seen.add(label)
        receiver, subject, strategy, environment, mode, cases = expected_runs[label]
        assert (row['receiver'], row['subject'], row['strategy']) == (receiver, subject, strategy)
        assert row['cases'] == [case['id'] for case in cases]
        command = commands[label]
        prefix = subject + '-' + strategy + '-' + environment
        entry = 'observe' if strategy == 'core' else 'surface_export'
        source = '$RUNS/' + receiver + '/' + prefix + '/' + ('control' if strategy == 'core' else 'emitted') + '.vive'
        assert commands[prefix + '-core-check']['argv'] == ['$VIVE_ROOT/core/.lake/build/bin/vive', 'check', source]
        if receiver == 'native':
            assert row['mode'] == mode and row['provider'] == environment
            assert command['stdin'] == ''.join(' '.join(map(str, case['input'] + [0 if environment == BAD else
                native.VARIANTS[case.get('provider_variant', 'original')]])) + '\n' for case in cases)
            actual = [native.decode(line) for line in command['stdout'].splitlines()]
            assert actual == [case['expected'] for case in cases]
            build = commands[prefix + '-' + mode + '-build']['argv']
            assert build[0] == 'clang-18' and command['argv'] == [build[-1]]
            for flag in native.MODES[mode]:
                assert flag in build
            exported = commands[prefix + '-export']
            assert exported['argv'][:6] == ['$VIVE_ROOT/core/.lake/build/bin/nativeC', 'export', source,
                                           entry, 'vive_observe', '--trust-foreign-module']
            assert exported['argv'][6:] == ['$VIVE_ROOT/core/bench/resource/escaping-choice/handles.vive',
                '--trust-foreign-module', '$RUNS/native-providers/' + environment + '/provider.vive']
            assert exported['stdout_bytes'] > 0
        else:
            assert row['environment'] == environment
            assert command['stdin'] == ''.join(reference.input_row(case) + '\n' for case in cases)
            assert command['argv'] == ['$LAKE', 'env', 'lean', '--run',
                '$VIVE_ROOT/surface/tests/resources/stored-choice/lossless/Trace.lean', source, entry]
            assert command['cwd'] == '$VIVE_ROOT/core'
            actual = [reference.decode_reference(line) for line in command['stdout'].splitlines()]
            assert actual == [reference.expected_reference(case) for case in cases]
        if strategy != 'core':
            emit = commands[prefix + '-emit']
            if temporary:
                assert emit['argv'][1:3]==['$VIVE_ROOT/surface/tests/temporary-words/emit.py','$RUNS/clients/'+subject+'.vive']
                result=json.loads(emit['stdout'])
                assert result['status']=='experimental-emission' and result['temporary_outputs'] is True
                assert result['source_admission']=='normal' and result['calls']==strategy and result['entry']=='run'
                assert result.get('lazy_locals',False) is lazy
                assert ('--lazy-locals' in emit['argv']) is lazy
                assert result.get('omit_scratch_drops', False) is terminal
                assert ('--omit-scratch-drops' in emit['argv']) is terminal
                if terminal: assert result['removed_terminal_drops'] > 0
            elif normal:
                assert emit['argv'][:3]==['$VIVE_ROOT/surface/vive','emit-core-export','$RUNS/clients/'+subject+'.vive']
                assert emit['argv'][emit['argv'].index('--core-query')+1]=='compiled'
                assert emit['stdout']==''
            else:
                assert emit['argv'][1:3] == [helper, '$RUNS/clients/' + subject + '.vive']
            assert emit['argv'][emit['argv'].index('--output') + 1] == source
            assert emit['argv'][emit['argv'].index('--calls') + 1] == strategy
            if not normal:
                result = json.loads(emit['stdout'])
                assert custody_checked(result['report']) and result['report']['public_admission'] is False
        counts[receiver] += len(actual)
    assert seen == expected_runs.keys()
    assert counts == dict(native=contract['native'], reference=contract['reference'])
