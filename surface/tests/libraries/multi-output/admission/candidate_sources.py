"""Apply only the independently recorded public-contract source correction."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read():
    data = json.loads((HERE / 'candidate.json').read_text())
    profile = json.loads((HERE / 'candidate-public.json').read_text())
    assert profile['status'] == 'frozen-explicit-public-contracts-before-qualification'
    assert profile['base'] == 'candidate.json' and profile['base_freeze'] == 'fb5e040c'
    assert profile['earlier_source_refusal'] == 'S_VISIBILITY'
    assert set(profile) == {'status', 'base', 'base_freeze', 'earlier_source_refusal', 'correction', 'sources'}
    assert set(profile['sources']) == set(data['sources'])
    for order, original in data['sources'].items():
        assert original.count('domain N=0..9;') == original.count('sum Reply {') == 1
        expected = original.replace('domain N=0..9;', 'pub domain N=0..9;').replace('sum Reply {', 'pub sum Reply {')
        assert profile['sources'][order] == expected
    data['sources'] = profile['sources']
    data['source_profile'] = 'explicit-public-contracts-v1'
    data['source_profile_base'] = 'fb5e040c'
    return data
