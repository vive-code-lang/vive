"""Validate every frozen inference observation, including refusal and mutation."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def validate(evidence):
    corpus = json.loads((HERE / 'cases.json').read_text())
    assert evidence['status'] == 'passed' and evidence['freeze_commit'] == '539f1778'
    assert set(evidence['runs']) == {'clang', 'gcc'}
    observations = []
    for entry in corpus['entries']:
        cases = [c for c in corpus['cases'] if (c['source'], c['entry']) ==
                 (entry['source'], entry['entry'])]
        rows = [dict(inputs=c['inputs'], ok=c['expected']['status'] == 'returned',
                     words=c['expected']['words'], fault=None) for c in cases]
        for strategy in ('inline', 'shared'):
            observations.append(dict(source=entry['source'], entry=entry['entry'],
                strategy=strategy, ids=[c['id'] for c in cases], reference=rows,
                native={profile: rows for profile in ('O0', 'O2', 'sanitized')}))
    for run in evidence['runs'].values():
        assert run['passed'] is True and run['status'] == 'passed'
        assert run['freeze_commit'] == evidence['freeze_commit']
        assert run['source_state_start'] == run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit'] == run['git_base'] == evidence['execution_source']
        assert run['core_tools_built_from'] == evidence['core_tools_built_from']
        assert (run['case_count'], run['reference_count'], run['native_count']) == (55, 110, 330)
        assert run['observations'] == observations
        assert run['bare_constructor_refusal']['code'] == 'S_INFERENCE'
        assert run['bare_constructor_refusal']['source'] == 'bare.vive'
        wrong = dict(inputs=[2], ok=True, words=[0], fault=None)
        assert run['controls'] == [dict(id='wrong-helper-value', admitted=True,
                                       detected=True, reference=wrong, native=wrong)]
        assert run['sanitizer_execution_stderr_audit'] == dict(case_run_files=110, nonempty=[])
