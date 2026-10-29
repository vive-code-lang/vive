"""Lossless deltas for the shared-join replay; preserve the original receipts."""
from copy import deepcopy
import json
from pathlib import Path
import re

from . import evidence

ROOT = Path(__file__).resolve().parents[4]
BASE = 'docs/research/results/failure-scope-experiment.json'
SCOPE = ('Actual shared-join run; all normalized runtime observations and command authorities '
         'equal the original. Only recorded expansion metadata and C emission lengths differ. '
         'No native timing or whole-agent gate.')


def materialize(data):
    assert data['format'] == 'failure-scope-join-replay-v1' and data['status'] == 'passed'
    assert data['scope'] == SCOPE
    assert data['base_report'] == BASE
    source = data['source_and_tools']
    assert re.fullmatch('[0-9a-f]{40}', source)
    base = json.loads((ROOT / BASE).read_text())
    assert data['baseline_source_and_tools'] == base['source_revision']
    result = deepcopy(base)
    result.update(source_revision=source, core_tools_built_from=source, source_files=data['source_files'])
    commands = {c['label']:c for c in result['commands']}
    assert set(data['command_changes']) <= commands.keys()
    for label, change in data['command_changes'].items():
        assert change and set(change) <= {'stdout','stdout_bytes'}
        assert label.endswith(('-emit','-isolated-check','-export'))
        commands[label].update(change)
    for row in result['source_checks']:
        row['isolated'] = json.loads(commands[row['id']+'-isolated-check']['stdout'])
    evidence.validate(result)
    assert data['native_observations'] == result['native_observations'] == 945
    assert data['reference_observations'] == result['reference_observations'] == 315
    return result


def archive(report):
    after = evidence.archive(report)
    before = json.loads((ROOT / BASE).read_text())
    allowed = {'source_revision','core_tools_built_from','source_files','source_checks','commands'}
    assert all(before[key] == value for key,value in after.items() if key not in allowed)
    assert after.keys() == before.keys()
    changes = {}
    for old,new in zip(before['commands'],after['commands'],strict=True):
        assert old.keys() == new.keys() and old['label'] == new['label']
        change = {key:value for key,value in new.items() if old[key] != value}
        if change:
            changes[new['label']] = change
    data = dict(format='failure-scope-join-replay-v1', status='passed', base_report=BASE,
        baseline_source_and_tools=before['source_revision'], source_and_tools=after['source_revision'],
        source_files=after['source_files'], command_changes=changes,
        native_observations=945, reference_observations=315,
        scope=SCOPE)
    assert materialize(data) == after
    return data
