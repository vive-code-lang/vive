"""Check retained observations against the independent literal corpus."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def validate(record):
    corpus = json.loads((HERE / 'cases.json').read_text())
    def wanted(case):
        value = case['expected']
        return dict(inputs=case['inputs'], ok=value['status'] == 'returned',
                    words=value.get('words', []), fault=None)
    assert record['status'] == 'passed' and record['passed'] is True
    assert record['source_freeze_commit'] == '32516c0'
    assert record['reference_count'] == 64 and record['native_count'] == 192
    runs = record['observations']
    assert len(runs) == 6
    assert {(r['strategy'], r['entry']) for r in runs} == {
        (s,e) for s in ('inline','shared') for e in corpus['dimensions']}
    for row in runs:
        expected = [wanted(c) for c in corpus['cases'] if c['entry'] == row['entry']]
        assert row['reference'] == expected
        assert set(row['native']) == {'O0', 'O2', 'sanitized'}
        assert all(values == expected for values in row['native'].values())
    expected = [wanted(c) for c in corpus['core_writeback_witness']]
    witness = record['core_witness']
    assert witness['reference'] == expected
    assert set(witness['native']) == {'O0', 'O2', 'sanitized'}
    assert all(values == expected for values in witness['native'].values())
    assert len(record['controls']) == 2
    controls = {c['id']: c for c in record['controls']}
    bypass = controls['bypass-scalar-snapshot']
    assert bypass['admitted'] is True and bypass['detected'] is True
    assert bypass['observed'] == [
        dict(inputs=[1,flag], ok=True, words=[flag,2,3], fault=None) for flag in (0,1)]
    alias = controls['alias-writing-inputs']
    assert alias['rejected'] is True
    assert 'requires a verified read-only scalar parameter' in alias['diagnostic']
    assert "'pair.left' may write back" in alias['diagnostic']
