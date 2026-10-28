"""Validate complete vector results against the independently frozen corpus."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE='d2c819386555d2566f5896ca233f60f015d899db'
TOOLS='61e26a79b6431c991cddf52cd4b94e9f5c8edc7c'


def validate(report, *, source=SOURCE, tools=TOOLS):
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
        assert run['source_state_start']['commit']==source and run['core_tools_built_from']==tools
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


def validate_core(report, *, source='9cff7e2506086ce8a3c37b43f7cfc6df8f6ac6ae', tools=TOOLS):
    assert report['status']=='passed' and set(report['runs'])=={'clang','gcc'}
    cases={row['id']:row for row in json.loads((HERE/'cases.json').read_text())['cases']}
    refs={key:{name:row['expected'][name] for name in ('status','words','allocation_attempts')}
          |dict(elements_held=0,fault=None) for key,row in cases.items()}
    for run in report['runs'].values():
        assert run['status']=='passed' and run['freeze']=='61e26a79'
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['commit']==source
        assert run['core_tools_built_from']==tools
        assert run['reference_count']==64 and run['native_count']==192
        assert set(run['reference'])=={'direct','adapter'}
        assert set(run['native'])=={arm+'-'+profile for arm in ('direct','adapter') for profile in ('O0','O2','sanitized')}
        for rows in run['reference'].values():
            assert len(rows)==32 and {r['id']:r['observed'] for r in rows}==refs
        for rows in run['native'].values():
            assert len(rows)==32 and {r['id']:r['observed'] for r in rows}=={k:r['expected'] for k,r in cases.items()}
        controls={r['id']:r for r in run['controls']}
        assert len(run['controls'])==4 and set(controls)=={arm+'-'+kind for arm in ('direct','adapter') for kind in ('wrong-head','missing-guard')}
        for label,row in controls.items():
            wrong_head=label.endswith('wrong-head');case='one' if wrong_head else 'bad-count'
            wrong=cases[case]['expected']|dict(words=[0,2,0,1]) if wrong_head else dict(status='returned',words=[0,153,17,18],allocation_attempts=4,requested_bytes=[32,64,128,256],successful_allocations=4,released_blocks=4,live_blocks=0)
            assert row['case']==case and row['admitted'] and row['detected']
            assert row['native']==wrong and row['native']!=cases[case]['expected']
            assert row['reference']=={k:wrong[k] for k in ('status','words','allocation_attempts')}|dict(elements_held=0,fault=None)
            assert row['reference']!=refs[case]
        commands={r['label']:r for r in run['commands']}
        assert len(commands)==len(run['commands'])==44 and all(r['exit_code']==0 for r in commands.values())
        for arm in ('direct','adapter'):assert commands[arm+'-sanitized']['stderr_bytes']==0
