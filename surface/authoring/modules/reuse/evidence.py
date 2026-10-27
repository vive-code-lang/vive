"""Require every declared authoring arm to match the independent literal corpus."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARMS = ('surface-modular', 'surface-flat', 'core-modular', 'core-flat')


def validate(evidence):
    cases = json.loads((HERE/'cases.json').read_text())['cases']
    assert evidence['status']=='passed' and set(evidence['runs'])=={'clang','gcc'}
    reference, native = {}, {}
    for arm in ARMS:
        for client in range(1,9):
            selected = [c for c in cases if c['client']==client]
            for strategy in (('inline','shared') if arm.startswith('surface') else ('direct',)):
                label = f'{arm}-{strategy}-{client}'
                reference[label] = [dict(id=c['id'],observed=dict(inputs=c['inputs'],
                    ok=c['expected']['status']=='returned',words=c['expected']['words'],fault=None)) for c in selected]
                for profile in ('O0','O2','sanitized'):
                    native[label+'-'+profile] = [dict(id=c['id'],observed=c['expected']) for c in selected]
    for run in evidence['runs'].values():
        assert run['status']=='passed' and run['passed'] is True
        assert run['protocol_commit']=='e51f8c6f'
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['tracked_clean'] is True
        assert run['source_state_start']['commit']==run['git_base']==evidence['execution_source']
        assert run['core_tools_built_from']==evidence['core_tools_built_from']
        assert run['independent_cases']==96 and run['reference_observations']==576 and run['native_observations']==1728
        assert run['reference']==reference and run['native']==native
        assert run['controls']==[dict(id='changed-helper-addend',admitted=True,detected=True,
            reference=dict(inputs=[0],ok=True,words=[0,2],fault=None),native=dict(status='returned',words=[0,2]))]
