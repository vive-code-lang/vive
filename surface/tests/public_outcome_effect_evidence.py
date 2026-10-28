"""Join retained effect observations to literal and historical independent cases."""
from collections import Counter
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('effect_contract',HERE/'public-outcomes/effects/replay.py')
contract=importlib.util.module_from_spec(spec);spec.loader.exec_module(contract)
SOURCE='82fcc0d89498ee4997d4abb00d210eb57dd515b9'
TOOLS='d3b571f70571d193dc97752e35f2345123116ce1'


def validate(report):
    assert report['status']=='passed' and set(report['runs'])=={'clang','gcc'}
    cases={row['id']:row for row in contract.cases()};assert len(cases)==62
    labels={entry+'-'+strategy for entry in ('run','forwarded') for strategy in ('inline','shared')}
    native_labels={label+'-'+profile for label in labels for profile in ('O0','O2','sanitized')}
    refs={name:dict(inputs=row['inputs'],ok=row['expected']['status']=='returned',
                   words=row['expected']['words'],fault=None) for name,row in cases.items()}
    def observations(rows):
        assert len(rows)==len({row['id'] for row in rows})==62
        return {row['id']:row['observed'] for row in rows}
    for cc,run in report['runs'].items():
        assert run['status']=='passed' and run['freeze']=='247a1067'
        assert run['source_state_start']==run['source_state_end']
        assert run['source_state_start']['commit']==SOURCE and run['core_tools_built_from']==TOOLS
        assert run['reference_count']==248 and run['native_count']==744
        assert set(run['reference'])==labels and set(run['native'])==native_labels
        for rows in run['reference'].values():assert observations(rows)==refs
        for rows in run['native'].values():assert observations(rows)=={k:r['expected'] for k,r in cases.items()}
        grants={row['id']:row for row in run['grants']}
        assert len(run['grants'])==len(grants)==8
        assert set(grants)=={label+suffix for label in labels for suffix in ('-no-grant','-wrong-grant')}
        assert all(row['stdout_empty'] for row in grants.values())
        controls={row['id']:row for row in run['controls']};assert len(controls)==len(run['controls'])==4
        assert set(controls)=={label+'-late-guard' for label in labels}
        for row in controls.values():
            assert row['admitted'] and row['native_detected'] and not row['reference_detected']
            assert row['reference']==refs['late-padding']
            assert row['native']==contract.CONTRACT['late_guard_control']['expected_wrong']
            assert row['native']!=cases['late-padding']['expected']
        commands={row['label']:row for row in run['commands']}
        # The original producer reused four model-admission labels before and
        # after mutation. Keep both process records; only the latter log survives.
        counts=Counter(row['label'] for row in run['commands'])
        assert len(run['commands'])==1178 and len(commands)==1174
        assert {name:count for name,count in counts.items() if count>1}=={
            label+'-model-admit':2 for label in controls}
        for row in run['commands']:
            assert row['exit_code']==(1 if row['label'] in grants else 0)
        sanitized={label+'-sanitized-'+case for label in labels for case in cases}
        assert len(sanitized)==248 and sanitized<=set(commands)
        assert all(commands[label]['stderr_bytes']==0 for label in sanitized)
        for label in controls:assert commands[label+'-admit']['exit_code']==commands[label+'-model-admit']['exit_code']==0
