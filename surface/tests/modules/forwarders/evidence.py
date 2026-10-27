"""Validate forwarding evidence against literal freezes, not compiler output."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = '0454add4740dbddc634be8d5a9bf07d3d1780dd2'
TOOLS = 'a83ac44d44873ea521ca192524e0fe9d09652f29'


def validate(evidence):
    holdouts = json.loads((HERE/'cases.json').read_text())
    asymmetric = json.loads((HERE/'asymmetric.json').read_text())
    policy = json.loads((ROOT/'surface/authoring/modules/outcome-reuse/cases.json').read_text())
    refusals = json.loads((HERE/'rejections.json').read_text())['cases']
    assert evidence['status'] == 'passed' and evidence['execution_source'] == SOURCE
    assert evidence['freeze_commit'] == 'c3152cf0' and evidence['asymmetric_freeze'] == '39b56f0e'
    assert evidence['core_tools_built_from'] == TOOLS
    assert set(evidence['runs']) == {'clang', 'gcc'}
    reference, native, commands = {}, {}, {'cc-version':0}

    def rows(cases):
        return [dict(id=c['id'], observed=dict(inputs=c['inputs'],
            ok=c['expected']['status']=='returned', words=c['expected']['words'], fault=None)) for c in cases]

    def lane(label, cases):
        reference[label] = rows(cases)
        for suffix in ('emit', 'check', 'reference'):
            commands[label+'-'+suffix] = 0
        for profile in ('O0', 'O2', 'sanitized'):
            native[label+'-'+profile] = rows(cases)
            for suffix in ('export', 'cc', 'observe'):
                commands[label+'-'+profile+'-'+suffix] = 0

    for arm in ('qualified-name', 'direct-name'):
        for client in range(1, 9):
            cases = [c for c in policy['cases'] if c['client']==client]
            for strategy in ('inline', 'shared'):
                lane(f'{arm}-{client}-{strategy}', cases)
    for corpus, sources in ((holdouts, ('bindings', 'explicit')),
                            (asymmetric, ('asymmetric', 'asymmetric_explicit'))):
        for source in sources:
            for entry in corpus['dimensions']:
                cases = [c for c in corpus['cases'] if c['entry']==entry]
                for strategy in ('inline', 'shared'):
                    lane(f'{source}-{entry}-{strategy}', cases)
    controls = []
    mutations = [('wrong-literal', 'plus-0', [0], [2]),
                 ('swapped-bound-positions', 'reverse-zero', [0], [1]),
                 ('swapped-unbound-positions', 'order-left', [1, 0], [1])]
    for name, case, inputs, words in mutations:
        for strategy in ('inline', 'shared'):
            label = name+'-'+strategy
            observation = [dict(inputs=inputs, ok=True, words=words, fault=None)]
            controls.append(dict(id=label, admitted=True, detected=True, unchanged_api=True,
                case=case, reference=observation, native=observation))
            for suffix in ('emit', 'check', 'reference', 'export', 'cc', 'observe'):
                commands[label+'-'+suffix] = 0
    for case in refusals:
        commands['reject-'+case['id']] = 2
    for run in evidence['runs'].values():
        assert run['status'] == 'passed' and run['passed'] is True
        assert run['freeze_commit'] == evidence['freeze_commit']
        assert run['diagnostic_correction'] == '61b4fed4'
        assert run['asymmetric_freeze'] == evidence['asymmetric_freeze']
        assert run['source_state_start'] == run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit'] == SOURCE and run['core_tools_built_from'] == TOOLS
        assert (run['reference_observations'], run['native_observations']) == (944, 2832)
        assert run['reference'] == reference and run['native'] == native
        assert run['controls'] == controls
        assert len(run['commands']) == len(commands)
        assert {row['label']:row['exit_code'] for row in run['commands']} == commands
        assert all(row['argv'] for row in run['commands'])
        assert [r['id'] for r in run['rejections']] == [c['id'] for c in refusals]
        for row, case in zip(run['rejections'], refusals):
            observed = row['observed']
            assert observed['code'] == case['diagnostic'] and observed['source'] == case['target']
            assert observed['line'] > 0 and observed['column'] > 0
        assert run['sanitizer_execution_stderr_audit'] == dict(batch_files=88, nonempty=[])
        apis = run['apis']
        assert set(apis) == {'bindings', 'explicit', 'asymmetric', 'asymmetric_explicit'} | {
            f'{arm}-{client}' for arm in ('qualified-name', 'direct-name') for client in range(1, 9)}
        assert apis['bindings'] == apis['explicit']
        assert apis['asymmetric'] == apis['asymmetric_explicit']
        assert apis['bindings']['functions'] == holdouts['api_contracts']
        assert apis['asymmetric']['functions'] == asymmetric['api_contracts']
        for client in range(1, 9):
            api = apis[f'direct-name-{client}']
            assert api == apis[f'qualified-name-{client}'] and api['module'] == f'client{client}'
            assert api['functions'] == {'run':dict(parameters=[['flags','policy.Flags'],
                ['primary','policy.Code'],['cleanup','policy.Code']], result='policy.Report')}
            assert api['domains'] == {'policy.Flags':[0,3], 'policy.Code':[0,7], 'policy.Data':[0,7]}
            assert api['sums'] == {'policy.Report':[
                ['Value',['policy.Data']], ['Read',['policy.Code']], ['Close',['policy.Code']],
                ['Both',['policy.Code','policy.Code']]]}
