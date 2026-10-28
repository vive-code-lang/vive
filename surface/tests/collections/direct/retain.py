"""Publish exact boundary observations; preserve failed inspection attempts."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--raw', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    raw = args.raw.resolve()
    records = {name: json.loads((raw / name / 'result.json').read_text()) for name in
               ('inspection-1', 'inspection-2', 'inspection-3', 'inspection-4', 'inspection-current')}
    cases = json.loads((Path(__file__).parent / 'cases.json').read_text())['cases']
    expected = [dict(inputs=c['inputs'], ok=True, words=c['expected']['words'], fault=None) for c in cases]
    for name, record in records.items():
        if name in ('inspection-1', 'inspection-2', 'inspection-3'):
            assert record['status'] == 'failed'
            continue
        assert record['status'] == 'passed' and record['reference_count'] == 8 and record['native_count'] == 32
        assert set(record['groups']) == {'vector', 'deque'} and len(record['refusals']) == 4
        for group in record['groups'].values():
            assert group['reference'] == expected
            assert set(group['native']) == {'clang-O2', 'clang-sanitized', 'gcc-O2', 'gcc-sanitized'}
            assert all(values == expected for values in group['native'].values())
        for receipt in record['commands']:
            if receipt['label'].endswith('-sanitized'):
                assert receipt['exit_code'] == 0 and not receipt['stderr']

    def normalize(value):
        if isinstance(value, dict): return {k: normalize(v) for k, v in value.items()}
        if isinstance(value, list): return [normalize(v) for v in value]
        if isinstance(value, str):
            return value.replace(str(ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake'), '$LAKE').replace(str(raw), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
        return value
    result = dict(schema_version=1, records=normalize(records),
        provenance='Original source/tool pins, complete checked interfaces, observations, command receipts and failed attempts retained. Local path prefixes normalized; generated Core/C and binaries remain local artifacts. These are Core boundary probes, not Surface connector qualification or a native proof.')
    args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
