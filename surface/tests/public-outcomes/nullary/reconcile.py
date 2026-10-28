"""Retain and validate the already-run proof-import reconciliation, without reruns."""
import argparse
import json
from pathlib import Path

from retain import expand

ROOT = Path(__file__).resolve().parents[4]
REVISION = '493e9bd09410dbf79d7868d8b5aee9b18355fb28'


def validate(record, original):
    assert record['scope'] == 'unused-bounds-and-policy-artifacts-only'
    assert set(record['bounds']) == {'clang','gcc'}
    for cc, run in record['bounds'].items():
        assert run['status']=='passed' and run['source']==run['core_tools']==REVISION
        assert run['freeze']=='449fa142'
        for key in ('groups','controls','compiler','reference_count','native_count'):
            assert run[key] == original['bounds'][cc][key], (cc,key)
        assert len(run['commands'])==len(original['bounds'][cc]['commands'])
        assert all(c['exit_code']==0 for c in run['commands'])
        logs = [c for c in run['commands'] if c['label'].endswith('-sanitized')]
        assert len(logs)==2 and all(c['stderr_bytes']==0 for c in logs)
    comparison = record['comparison']
    assert comparison['status']=='passed' and comparison['core_tools']==REVISION
    assert comparison['revisions']==dict(before='e90a99b951bbee6adf00c0a49b50889f91ea4ede',after=REVISION)
    for key in ('policy','results','compilers'):
        assert comparison[key]==original['comparison'][key], key
    assert len(comparison['commands'])==len(original['comparison']['commands'])
    assert all(c['exit_code']==0 for c in comparison['commands'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--raw',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    raw = args.raw.resolve()
    record = dict(schema_version=1,scope='unused-bounds-and-policy-artifacts-only',
        bounds={cc:json.loads((raw/('reconciled-bounds-'+cc+'.json')).read_text()) for cc in ('clang','gcc')},
        comparison=json.loads((raw/'reconciled-artifacts.json').read_text()),
        provenance='Exact earlier 493e9bd0 records; private path prefixes normalized. No new execution. The full public/physical qualification remains separately pinned at f6fff5c4.')
    def normalize(value):
        if isinstance(value,dict): return {k:normalize(v) for k,v in value.items()}
        if isinstance(value,list): return [normalize(v) for v in value]
        if isinstance(value,str):
            return value.replace(str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake'),'$LAKE').replace(str(raw),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
        return value
    record = normalize(record)
    original = expand(json.loads((ROOT/'docs/spec/results/surface-nullary-inputs.json').read_text()))
    validate(record,original)
    args.output.write_text(json.dumps(record,indent=2)+'\n')


if __name__=='__main__':
    main()
