"""Retain literal scalar replay evidence; provider-source protection stays separate."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[3]
PIN = '4929013ade6aad7807bd856e0e343e93f16c29e9'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(data, packet):
    require(data['status'] == 'passed-frozen-scalar-pattern-bindings', 'not a completed scalar receipt')
    require(data['source_revision'] == data['core_tools_built_from'] == PIN, 'wrong actual source/tools')
    require(data['coverage'] == dict(literal_cases=43, units=4, Reference=172, native=344, builds=8,
                                     source_refusals=28, admission_only=4), 'wrong finite scope')
    require(data['cases'] == packet['cases'], 'changed literal packet')
    wanted = [dict(inputs=c['inputs'], **c['expected']) for c in packet['cases']]
    commands = data['commands']
    require(len(commands) == 70 and len({c['label'] for c in commands}) == 70, 'incomplete/duplicate actors')
    labels = {c['label']:c for c in commands}
    guards = ['initial']
    for command in commands:
        require(command['outcome'] == 'completed', 'incomplete actor')
        guards += [command['label']+'-before', command['label']+'-after']
    guards += ['final']
    require([g['label'] for g in data['guards']] == guards, 'missing or reordered guards')
    require(all(g['revision'] == PIN and g['dirty'] == '' for g in data['guards']), 'dirty source boundary')
    require({(u['strategy'],u['role']) for u in data['units']} ==
            {(s,r) for s in ('inline','shared') for r in ('candidate','explicit-match')}, 'missing treatment')
    for unit in data['units']:
        label = unit['strategy']+'-'+unit['role']
        require(unit['reference'] == wanted and set(unit['native']) == {'O0','O2'}, 'wrong Reference/profile set')
        for suffix, rows in [('reference',unit['reference']), *unit['native'].items()]:
            require(rows == wanted, 'literal mismatch')
            command = labels[label+'-'+suffix]
            parsed = [json.loads(line) for line in command['stdout'].splitlines()]
            require(command['returncode'] == 0 and parsed == rows, 'raw observation differs')
            for row in rows+parsed:
                require(type(row['ok']) is bool and all(type(n) is int for n in row['inputs']+row['words']),
                        'Boolean/integer coercion in observation')
        proc = next(p for p in unit['snapshot']['interface']['procedures'] if p['name'] == 'surface_export')
        require(len(proc['formals']) == 9, 'wrong callable arity')
        for index, formal in enumerate(proc['formals']):
            expected = (True,True,True) if index < 8 else (False,True,False)
            require(formal['ty'] == {'kind':'word'} and formal['loanFrom'] is None and
                    tuple(formal[k] for k in ('entry','ok','err')) == expected, 'wrong callable contract')
        for profile in ('O0','O2'):
            argv = labels[label+'-'+profile+'-build']['argv']
            require('-include' in argv and argv[argv.index('-include')+1] == '$VIVE_ROOT/surface/tests/pattern-bindings/observer.h', 'unchecked native ABI')
    require(len(data['cleanup']) == 8 and all(c['absent'] is True and c['active_consumers'] == []
                                             for c in data['cleanup']), 'incomplete retirement')
    require(sum(c['allocated_bytes'] for c in data['cleanup']) == 163840, 'changed cleanup evidence')


class PatternBindingEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = json.loads(gzip.decompress((ROOT/'docs/research/results/surface-pattern-bindings/runtime.json.gz').read_bytes()))
        cls.packet = json.loads((ROOT/'surface/tests/pattern-bindings/cases.json').read_text())

    def test_retained_runtime_obeys_all_frozen_literals_and_callable_masks(self):
        validate(self.raw, self.packet)

    def test_lost_snapshot_wrong_result_or_dirty_guard_cannot_pass(self):
        for edit in ('result','raw-bool','snapshot','guard','header','cleanup'):
            data = deepcopy(self.raw)
            if edit == 'result': data['units'][0]['native']['O2'][0]['words'] = [1]
            elif edit == 'raw-bool':
                row = next(c for c in data['commands'] if c['label'] == 'inline-candidate-O0')
                values = [json.loads(line) for line in row['stdout'].splitlines()]
                values[0]['words'] = [False]
                row['stdout'] = '\n'.join(map(json.dumps, values))+'\n'
            elif edit == 'snapshot': data['units'][0]['snapshot']['interface']['procedures'][0]['formals'][-1]['err'] = True
            elif edit == 'guard': data['guards'][0]['dirty'] = ' M surface/compiler/parser.py'
            elif edit == 'header':
                row = next(c for c in data['commands'] if c['label'] == 'inline-candidate-O0-build')
                row['argv'].remove('-include')
            else: data['cleanup'][0]['absent'] = False
            with self.subTest(edit=edit), self.assertRaises(ValueError): validate(data, self.packet)


if __name__ == '__main__': unittest.main()
