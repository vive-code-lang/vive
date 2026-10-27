"""Require every declared authoring arm to match the independent literal corpus."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARMS = ('surface-modular', 'surface-flat', 'core-modular', 'core-flat')
SELECTED_ARMS = ('core-selected-modular', 'core-selected-flat')


def validate(evidence, selected=False):
    arms = SELECTED_ARMS if selected else ARMS
    lanes = 2 if selected else 6
    cases = json.loads((HERE/'cases.json').read_text())['cases']
    assert evidence['status']=='passed' and set(evidence['runs'])=={'clang','gcc'}
    reference, native = {}, {}
    for arm in arms:
        for client in range(1,9):
            chosen = [c for c in cases if c['client']==client]
            for strategy in (('inline','shared') if arm.startswith('surface') else ('direct',)):
                label = f'{arm}-{strategy}-{client}'
                reference[label] = [dict(id=c['id'],observed=dict(inputs=c['inputs'],
                    ok=c['expected']['status']=='returned',words=c['expected']['words'],fault=None)) for c in chosen]
                for profile in ('O0','O2','sanitized'):
                    native[label+'-'+profile] = reference[label]
    for run in evidence['runs'].values():
        assert run['status']=='passed' and run['passed'] is True
        assert run['protocol_commit']=='634cbfc5'
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit']==run['git_base']==evidence['execution_source']
        assert run['core_tools_built_from']==evidence['core_tools_built_from']
        assert run['independent_cases']==192 and run['reference_observations']==192*lanes and run['native_observations']==576*lanes
        if selected: assert run['arms'] == list(SELECTED_ARMS)
        assert run['reference']==reference and run['native']==native
        assert run['controls']==[dict(id='swapped-error-causes',admitted=True,detected=True,
            reference=dict(inputs=[3,2,6],ok=True,words=[3,6,2],fault=None),
            native=dict(inputs=[3,2,6],ok=True,words=[3,6,2],fault=None))]
        assert run['sanitizer_execution_stderr_audit'] == dict(case_run_files=192*lanes, nonempty=[])
        sources = [p.relative_to(HERE.parents[3]).as_posix() for arm in arms
                   for p in sorted((HERE/arm).glob('*.vive'))]
        assert run['source_paths'] == sources
