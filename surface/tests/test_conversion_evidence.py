"""Literal conversion outcomes remain independent of emitter decisions."""
import json
import importlib
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[2]
CASES=ROOT/'surface/tests/conversions/cases.json'
REPORTS=ROOT/'docs/research/results/conversion-guards'


def validate(data):
    cases=json.loads(CASES.read_text())['cases']
    assert data['status']=='passed' and data['working_changes']==[]
    assert data['source_revision']==data['core_tools_built_from']
    assert data['oracle_freeze']=='e1bb6ae1'
    assert data['reference_observations']==58 and data['native_observations']==174
    commands={c['label']:c for c in data['commands']}
    assert len(commands)==len(data['commands'])
    assert all(c['exit_code']==0 and not c['stderr'] for c in commands.values())
    entries={(r['strategy'],r['entry']):r for r in data['entries']}
    assert len(entries)==len(data['entries'])==18
    for strategy in ('inline','shared'):
        for name in {c['entry'] for c in cases}:
            selected=[c for c in cases if c['entry']==name];label=strategy+'-'+name
            row=entries[strategy,name]
            assert row['core_bytes']>0 and row['c_bytes']==commands[label+'-export']['stdout_bytes']
            assert commands[label+'-emit']['argv'][:2]==['$VIVE_ROOT/surface/vive','emit-core-export']
            assert commands[label+'-admit']['argv'][:2]==['$VIVE_ROOT/core/.lake/build/bin/vive','check']
            for i,case in enumerate(selected):
                wanted={'status':'err','result':None} if case['value'] is None else {'status':'ok','result':case['value']}
                assert json.loads(commands[label+'-reference-'+str(i)]['stdout'])==wanted
            for mode in ('O0','O2','sanitized'):
                actual=[tuple(map(int,line.split())) for line in commands[label+'-'+mode+'-run']['stdout'].splitlines()]
                wanted=[(0,18446744073709551598) if c['value'] is None else (1,c['value']) for c in selected]
                assert actual==wanted
                assert row['sizes'][mode]['text_bytes']==next(int(s.split()[1]) for s in commands[label+'-'+mode+'-size']['stdout'].splitlines() if s.startswith('.text '))
                build=commands[label+'-'+mode+'-build']['argv']
                assert build[0]=='clang-18'
                if mode=='sanitized':assert '-fsanitize=address,undefined' in build and '-fno-sanitize-recover=all' in build


class ConversionEvidence(unittest.TestCase):
    def test_before_and_after_execute_all_frozen_cases(self):
        for name in ('before','after'):
            with self.subTest(revision=name):validate(json.loads((REPORTS/(name+'.json')).read_text()))

    def test_provider_and_resource_histories_survive_containment(self):
        evidence=importlib.import_module('surface.tests.resources.failure-scope.evidence')
        for name in ('resources','neighbors'):
            with self.subTest(suite=name):
                evidence.validate_normal(json.loads((REPORTS/(name+'.json')).read_text()))

    def test_falsely_successful_overflow_or_modified_trap_output_fails(self):
        for value in ('1 256','0 0'):
            data=json.loads((REPORTS/'after.json').read_text())
            row=next(c for c in data['commands'] if c['label']=='inline-intermediate-O2-run')
            lines=row['stdout'].splitlines();lines[-1]=value;row['stdout']='\n'.join(lines)+'\n'
            with self.subTest(value=value),self.assertRaises(AssertionError):validate(data)
