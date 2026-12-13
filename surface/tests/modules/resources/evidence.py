"""Validate literal behavior, physical custody and exact refusal transforms."""
import copy
import json
from pathlib import Path

from surface.tests.retained_evidence.core_source import frozen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def validate(evidence):
    corpus = json.loads((HERE/'corpus.json').read_text())
    cases = json.loads((ROOT/corpus['oracle']).read_text())['cases']
    refusals = json.loads((HERE/'rejections.json').read_text())['cases']
    assert evidence['status'] == 'passed' and evidence['freeze_commit'] == 'b28c45cc'
    assert evidence['execution_source'] == '8be685ad29e6a9e9b5db11341a31abeaea5baa94'
    assert evidence['core_tools_built_from'] == 'a83ac44d44873ea521ca192524e0fe9d09652f29'
    assert set(evidence['runs']) == {'clang', 'gcc'}
    assert len(cases) == corpus['case_count'] == 42
    reference, native, grants, transforms = {}, {}, [], []
    for root in corpus['roots']:
        for entry in corpus['entries']:
            for strategy in ('inline', 'shared'):
                label = f'{Path(root).stem}-{entry}-{strategy}'
                reference[label] = [dict(id=c['id'], observed=dict(inputs=c['inputs'],
                    ok=c['expected']['status']=='returned', words=c['expected']['words'],
                    fault=None)) for c in cases]
                for profile in ('O0', 'O2', 'sanitized'):
                    native[label+'-'+profile] = [dict(id=c['id'], observed=c['expected']) for c in cases]
                grants += [dict(id=label+'-'+kind, stdout_empty=True)
                           for kind in ('ungranted', 'wrong-grant')]
    for case in refusals:
        count = 1 if 'append' in case else frozen(evidence['freeze_commit'], HERE / case['target']).count(case['replace'][0])
        assert count > 0
        transforms.append(dict(id=case['id'], target=case['target'],
            action='append' if 'append' in case else 'replace-all', occurrences=count,
            source_matches_frozen_transform=True))
    wrong = copy.deepcopy(cases[0]['expected'])
    wrong['words'] = [0, 9, 0, 0]
    wrong['events'][2] = 'read:inner:ok:9'
    control = dict(id='read-other-live-owner', admitted=True, detected=True, native=wrong,
                   reference=dict(inputs=[0, 2], ok=True, words=[0, 9, 0, 0], fault=None))
    for run in evidence['runs'].values():
        assert run['status'] == 'passed' and run['passed'] is True
        assert run['freeze_commit'] == evidence['freeze_commit']
        assert run['source_state_start'] == run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit'] == run['git_base'] == evidence['execution_source']
        assert run['core_tools_built_from'] == evidence['core_tools_built_from']
        assert (run['case_count'], run['reference_count'], run['native_count']) == (42, 336, 1008)
        assert run['reference'] == reference and run['native'] == native
        assert run['grants'] == grants
        assert run['grant_diagnostic_audit'] == dict(case_run_files=16,
            empty_stdout=True, required_host_trust_in_every_stderr=True)
        assert run['rejection_transforms'] == transforms
        assert [r['id'] for r in run['rejections']] == [c['id'] for c in refusals]
        for row, case in zip(run['rejections'], refusals):
            diagnostic = row['diagnostic']
            assert diagnostic['code'] == case['diagnostic']
            assert diagnostic['source'] == case['target']
            assert diagnostic['line'] > 0 and diagnostic['column'] > 0
        diagnostic = run['missing_library']
        assert diagnostic['code'] == 'S_LIBRARY' and diagnostic['source'] == 'worker.vive'
        assert diagnostic['line'] > 0 and diagnostic['column'] > 0
        assert run['controls'] == [control]
        assert run['sanitizer_execution_stderr_audit'] == dict(case_run_files=336, nonempty=[])


def validate_emissions(evidence):
    assert evidence['status'] == 'passed'
    assert evidence['prior_source'] == '18994e037b7e014f6545f32a9a989bbd790a79eb'
    assert evidence['current_source'] == '8be685ad29e6a9e9b5db11341a31abeaea5baa94'
    pairs = [('nested/program.vive', 'nested/library.vive'),
             ('owned/direct.vive', 'exit-policy-foreign.vive'),
             ('nested/transitions/program.vive', 'nested/transitions/library.vive')]
    assert evidence['comparisons'] == [dict(source='surface/tests/resources/'+source,
        provider='surface/tests/resources/'+provider, strategy=strategy, identical=True)
        for source, provider in pairs for strategy in ('inline', 'shared')]
