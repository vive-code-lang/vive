"""Validate complete vector results against the independently frozen corpus."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE='d2c819386555d2566f5896ca233f60f015d899db'
TOOLS='61e26a79b6431c991cddf52cd4b94e9f5c8edc7c'


def validate(report):
    assert report['status']=='passed' and set(report['runs'])=={'clang','gcc'}
    cases={row['id']:row for row in json.loads((HERE/'cases.json').read_text())['cases']}
    assert len(cases)==32
    refs={key:{name:row['expected'][name] for name in ('status','words','allocation_attempts')}
            |dict(elements_held=0,fault=None) for key,row in cases.items()}
    def observations(rows):
        assert len(rows)==len({row['id'] for row in rows})==32
        return {row['id']:row['observed'] for row in rows}
    for run in report['runs'].values():
        assert run['status']=='passed' and run['freeze']=='61e26a79'
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['commit']==SOURCE and run['core_tools_built_from']==TOOLS
        assert run['reference_count']==64 and run['native_count']==192
        assert set(run['reference'])=={'inline','shared'}
        assert set(run['native'])=={strategy+'-'+profile for strategy in ('inline','shared') for profile in ('O0','O2','sanitized')}
        for rows in run['reference'].values():assert observations(rows)==refs
        for rows in run['native'].values():assert observations(rows)=={key:row['expected'] for key,row in cases.items()}
        refusals={row['id']:row for row in run['refusals']}
        assert len(run['refusals'])==3 and set(refusals)=={'abandon','double-release','use-after-release'}
        assert all(row['diagnostic']['code']=='S_RESOURCE' for row in refusals.values())
        controls={row['id']:row for row in run['controls']}
        assert len(run['controls'])==4 and set(controls)=={strategy+'-'+control for strategy in ('inline','shared') for control in ('wrong-pop','lost-refused-prefix')}
        for name,row in controls.items():
            case='one' if name.endswith('wrong-pop') else 'denied-growth'
            words=[0,0,0,1] if case=='one' else [2,0,0,0]
            assert row['case']==case and row['admitted'] and row['detected']
            assert row['reference']==refs[case]|dict(words=words) and row['reference']!=refs[case]
            assert row['native']==cases[case]['expected']|dict(words=words)
            assert row['native']!=cases[case]['expected']
        commands={row['label']:row for row in run['commands']}
        assert len(commands)==len(run['commands'])==53
        assert all(row['exit_code']==(2 if name in refusals else 0) for name,row in commands.items())
        for strategy in ('inline','shared'):assert commands[strategy+'-sanitized']['stderr_bytes']==0
