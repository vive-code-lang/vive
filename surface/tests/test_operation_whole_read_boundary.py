"""Whole-read refusal evidence cannot stand in for executing its desired outcomes."""
from copy import deepcopy
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]


def validate(record, *, frame_details=False, public_source=False):
    assert record['status'] == 'passed' and record['working_changes'] == []
    assert re.fullmatch('[0-9a-f]{40}', record['source_revision'])
    assert record['source_revision'] == record['core_tools_built_from']
    assert record['route'] == ('normal public CLI' if public_source else 'modules.load(experimental_nested=True)')
    assert all(record[key] is False for key in ('public_admission', 'native_execution', 'desired_outcomes_executed'))
    corpus = json.loads((ROOT / 'surface/tests/operations/whole_read/cases.json').read_text())
    assert len(record['commands']) == (8 if public_source else 4)
    assert len(record['refusals']) == 4
    interfaces = {}
    for index, (engine, case) in enumerate((engine, case) for engine in ('interpreted', 'compiled')
                                          for case in corpus['refusals']):
        query = record['commands'][index * (2 if public_source else 1)]
        assert query['label'] == engine + '-' + case['id']
        assert query['exit_code'] == 0 and not query['stderr']
        assert query['argv'] == ['$VIVE_ROOT/surface/vive', 'core-api', '$RUNS/' + engine + '/protocol.vive',
                                 '--core-query', engine, '--lake', '$LAKE']
        interface = json.loads(query['stdout']); interfaces[engine, case['id']] = interface
        assert not {'fixture_ready', 'decode_target', 'decode_ack'} & {p['name'] for p in interface['procedures']}
        refusal = record['refusals'][index]
        diagnostic = dict(code=case['code'], message=case['message_contains'], line=1,
                          column=130 if case['wrapper'] else 56, source='candidate.vive')
        if frame_details and case['wrapper']:
            diagnostic['details'] = dict(kind='outer-exit-frame-mismatch', exit='ok',
                previous_return=dict(line=1, column=102, source='candidate.vive'),
                only_previous=[dict(name='next', core_type='Ready', anchor='slot')], only_here=[])
        assert refusal == dict(engine=engine, case=case['id'], diagnostic=diagnostic)
        if public_source:
            command = record['commands'][index * 2 + 1]
            assert command['label'] == engine + '-' + case['id'] + '-public-refusal'
            assert command['argv'] == ['$VIVE_ROOT/surface/vive', 'check', '$RUNS/' + engine + '/candidate.vive',
                '--core-library', '$RUNS/' + engine + '/protocol.vive', '--core-query', engine, '--lake', '$LAKE']
            assert command['exit_code'] == 2 and not command['stdout']
            assert json.loads(command['stderr'])['diagnostic'] == diagnostic
    for case in corpus['refusals']:
        assert interfaces['interpreted', case['id']] == interfaces['compiled', case['id']]
    before = interfaces['compiled', 'missing-later-input']
    after = deepcopy(interfaces['compiled', 'unequal-outer-frames'])
    wrappers = [p for p in after['procedures'] if p['name'] == 'fixture_target_with_ack']
    assert len(wrappers) == 1
    after['procedures'].remove(wrappers[0]); assert after == before
    wrapper = wrappers[0]
    assert wrapper['params'] == wrapper['keyParams'] == wrapper['orderParams'] == []
    actual = [(f['name'], f['ty'], f['entry'], f['ok'], f['err'], f['loanFrom']) for f in wrapper['formals']]
    nominal = lambda name, *args: dict(kind='nominal', name=name,
                                      arguments=[dict(kind='nominal', name=a, arguments=[]) for a in args])
    assert actual == [
        ('slot', {'kind':'slice','element':{'kind':'word'}}, True, True, True, None),
        ('both', nominal('Read','Both'), True, False, True, 'slot'),
        ('notice', nominal('Receipt','Target'), True, False, False, 'slot'),
        ('ack', nominal('Receipt','Ack'), True, True, True, 'slot'),
        ('value', {'kind':'word'}, True, True, True, None),
        ('data', {'kind':'buffer','element':{'kind':'word'}}, False, True, False, None),
        ('late', nominal('LateAck'), False, True, False, 'slot'),
    ]


class OperationWholeReadBoundary(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / 'docs/research/results/operation-composition-boundaries.json').read_text())

    def test_actual_queries_preserve_the_two_distinct_boundaries(self):
        validate(self.record)

    def test_normal_cli_keeps_both_whole_client_refusals_after_nested_admission(self):
        record = json.loads((ROOT / 'docs/research/results/operation-composition-public-boundaries.json').read_text())
        validate(record, frame_details=True, public_source=True)
        record['commands'].pop()
        with self.assertRaises(AssertionError):
            validate(record, frame_details=True, public_source=True)

    def test_missing_receipts_and_execution_claims_reject(self):
        for mutation in ('missing-query', 'missing-refusal', 'widened-authority', 'native', 'outcomes'):
            record = deepcopy(self.record)
            if mutation == 'missing-query': record['commands'].pop()
            elif mutation == 'missing-refusal': record['refusals'].pop()
            elif mutation == 'widened-authority': record['commands'][0]['argv'].append('--within')
            elif mutation == 'native': record['native_execution'] = True
            else: record['desired_outcomes_executed'] = True
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate(record)

    def test_actual_replay_adds_precise_frame_details_without_changing_queries(self):
        delta = json.loads((ROOT / 'docs/research/results/operation-frame-diagnostics.json').read_text())
        self.assertEqual(delta['base_report'], 'operation-composition-boundaries.json')
        self.assertEqual(set(delta['replace_top_level']), {'source_revision', 'core_tools_built_from', 'refusals'})
        record = {**self.record, **delta['replace_top_level']}
        validate(record, frame_details=True)
        for key, value in (('anchor', None), ('core_type', 'word')):
            bad = deepcopy(record)
            bad['refusals'][1]['diagnostic']['details']['only_previous'][0][key] = value
            with self.subTest(key=key), self.assertRaises(AssertionError):
                validate(bad, frame_details=True)


if __name__ == '__main__':
    unittest.main()
