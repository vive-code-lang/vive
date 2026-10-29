"""Reconstruct unchanged normalized receipts from their retained original runs."""
from copy import deepcopy
import json
from pathlib import Path
import re

from .evidence import validate as native_validate
from .reference_evidence import validate as reference_validate, validate_native_common

ROOT = Path(__file__).resolve().parents[5]
BASES = {
    'native': 'docs/research/results/stored-choice-lossless-native.json',
    'reference': 'docs/research/results/stored-choice-lossless-reference.json',
}


def materialize(data):
    assert data['format'] == 'lossless-resource-replay-v1' and data['status'] == 'passed'
    revision = data['source_and_tools']
    assert re.fullmatch('[0-9a-f]{40}', revision)
    assert set(data['runs']) == set(BASES)
    output = {}
    for profile, path in BASES.items():
        record = data['runs'][profile]
        assert record['base_report'] == path
        base = json.loads((ROOT / path).read_text())
        assert record['original_source_and_tools'] == base['source_revision'] == base['core_tools_built_from']
        assert record['overrides'] == {'source_revision': revision, 'core_tools_built_from': revision}
        replay = deepcopy(base)
        replay.update(record['overrides'])
        assert record['command_count'] == len(replay['commands'])
        output[profile] = replay
    native_validate(output['native'])
    reference_validate(output['reference'])
    validate_native_common(output['reference'], output['native'])
    assert data['native_observations'] == 279 and data['reference_observations'] == 93
    assert set(data['identical_emitted_c_bytes']) == {'inline/generated.c', 'shared/generated.c', 'core/generated.c'}
    for name, length in data['identical_emitted_c_bytes'].items():
        strategy = name.split('/')[0]
        export = next(c for c in output['native']['commands'] if c['label'] == strategy + '-export')
        assert length == export['stdout_bytes'] > 0
    return output
