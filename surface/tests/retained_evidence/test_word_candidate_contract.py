"""Freeze source/provider intent and freshness/grant refusals before admission."""
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission'


def validate(data):
    assert data['status'] == 'frozen-before-normal-word-loader-change'
    assert data['admission'] == 'candidate-unimplemented'
    assert set(data['sources']) == {'err-first', 'ok-first'}
    assert 'sum Reply { Err(N), Ok(N,N) }' in data['sources']['err-first']
    assert 'sum Reply { Ok(N,N), Err(N) }' in data['sources']['ok-first']
    for source in data['sources'].values():
        assert 'import extra;' in source and 'deliver(n:N)->Reply;' in source
        assert 'pub other(n:N)->N' in source and 'helper(n:N)->N' in source
    cases = {c['id']: c for c in data['cases']}
    assert len(cases) == len(data['cases']) == data['case_count'] == 27
    stale = {'stale-retry', 'root-private-body', 'root-public-sibling', 'unused-source-import',
        'provider-body', 'provider-private-body', 'provider-unused-import', 'provider-transitive-body',
        'root-restored-mtime', 'provider-restored-mtime', 'provider-retarget', 'transitive-retarget',
        'source-only-revision', 'api-as-revision'}
    for name in stale:
        assert cases[name]['expected'] == 'E_STALE'
    for name in ('provider-retarget', 'transitive-retarget'):
        assert cases[name]['old_target_intact'] is True
    assert cases['wrong-provider-input-name']['old_edit'] == 'E_STALE'
    assert cases['wrong-provider-input-name']['fresh_check'] == 'S_LIBRARY'
    for name, code in {'invalid-provider': 'S_CORE_REJECTED', 'injected-body': 'S_SYNTAX',
                       'unbound-body': 'S_NAME', 'wrong-return-type': 'S_TYPE', 'bodyless-selection': 'E_ENTRY'}.items():
        assert cases[name]['expected'] == code
    assert cases['valid-body-edit']['body'] == '{ return Ok(n,7); }'
    assert cases['valid-body-edit']['expected'] == 'applied'
    for name in ('ungranted-host', 'source-grant', 'wrapper-grant', 'same-bytes-wrong-grant'):
        assert cases[name]['exit_code'] == 1 and cases[name]['expected'] == 'requires host trust'
    assert cases['exact-provider-grant']['grant'] == 'foreign.vive'
    assert cases['exact-provider-grant']['exit_code'] == 0
    assert cases['legacy-scalar-result'] == dict(id='legacy-scalar-result', kind='legacy',
        source='legacy.vive', provider='legacy-provider.vive', expected='unchanged')
    foreign = data['files']['foreign.vive']
    assert 'private foreign trusted nounwind proc raw c vive_word_candidate' in foreign
    assert 'proc deliver in n:word' in foreign and 'call raw n left right code' in foreign
    assert '++vive_word_calls;' in data['host_source']
    assert len(data['histories']) == 2
    for row in data['histories']:
        err = 0 if row['order'] == 'err-first' else 1
        ok = 1 - err
        assert row['baseline'] == [dict(inputs=[0], ok=True, words=[err, 4, 0]),
            dict(inputs=[1], ok=True, words=[ok, 1, 1]), dict(inputs=[9], ok=True, words=[ok, 9, 9]),
            dict(inputs=[10], ok=False, words=[]), dict(inputs=[18446744073709551615], ok=False, words=[])]
        assert row['provider_body_changed'] == [dict(inputs=[1], ok=True, words=[ok, 1, 7]), dict(inputs=[9], ok=True, words=[ok, 9, 7])]
        assert row['transitive_body_changed'] == [dict(inputs=[1], ok=True, words=[ok, 6, 1]), dict(inputs=[9], ok=True, words=[ok, 6, 9])]
        assert row['edited_body'] == [dict(inputs=[0], ok=True, words=[ok, 0, 7]), dict(inputs=[9], ok=True, words=[ok, 9, 7])]
        assert row['host_extra'] == [dict(inputs=[6], ok=False, words=[], host_calls=1),
            dict(inputs=[7], ok=False, words=[], host_calls=1), dict(inputs=[10], ok=False, words=[], host_calls=0)]
    for control in data['controls']:
        if 'corpus' in control:
            assert (HERE / control['corpus']).is_file()
    bounded = next(c for c in data['controls'] if c['profile'] == 'bounded-bool-zero-input')
    assert bounded['freeze'] == 'a34cc032' and bounded['deferred_wide_cases'] == 576


class WordCandidateContract(unittest.TestCase):
    def test_literal_contract_preserves_body_freshness_and_exact_host_authority(self):
        validate(json.loads((HERE / 'candidate.json').read_text()))

    def test_missing_staleness_weaker_grants_or_changed_runtime_intent_are_rejected(self):
        for defect in ('case', 'stale', 'grant', 'host-counter', 'runtime', 'deferred'):
            data = json.loads((HERE / 'candidate.json').read_text())
            if defect == 'case':
                data['cases'].pop()
            elif defect in ('stale', 'grant'):
                name = 'provider-body' if defect == 'stale' else 'same-bytes-wrong-grant'
                row = next(c for c in data['cases'] if c['id'] == name)
                row['expected'] = 'applied' if defect == 'stale' else 'admitted'
            elif defect == 'host-counter':
                data['histories'][0]['host_extra'][2]['host_calls'] = 1
            elif defect == 'runtime':
                data['histories'][0]['provider_body_changed'][0]['words'][-1] = 1
            else:
                next(c for c in data['controls'] if c['profile'] == 'bounded-bool-zero-input')['deferred_wide_cases'] = 0
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
