"""Retain complete observations with reversible structural deduplication."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'$ref'}:
                return visit(record['pool'][value['$ref']])
            return {key: visit(item) for key, item in value.items()}
        if isinstance(value, list):
            return [visit(item) for item in value]
        return value
    return visit(record['records'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--raw', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    raw = args.raw.resolve()
    def read(name):
        record = json.loads((raw / (name + '.json')).read_text())
        assert record['status'] == 'passed', name
        return record
    main_runs = {cc: read('main-' + cc) for cc in ('clang', 'gcc')}
    source = main_runs['clang']['source_state_start']['commit']
    tools = main_runs['clang']['core_tools_built_from']
    records = dict(main=dict(status='passed', execution_source=source, core_tools_built_from=tools,
                             promotion_correction='8e9c8718', runs=main_runs),
                   bounds_before=read('bounds-before'),
                   bounds={cc: read('bounds-' + cc) for cc in ('clang', 'gcc')},
                   physical={arm: read('effects-' + arm + '/result') for arm in ('before', 'after')},
                   comparison=read('artifact-comparison'))
    for arm, record in records['physical'].items():
        for receipt in record['commands']:
            # All observation/command semantics remain. These process-scheduling
            # fields are unused: no timing or unique-process claim is made.
            for field in ('pid', 'start', 'end', 'affinity'):
                receipt.pop(field)
            receipt['stderr_bytes'] = (raw / ('effects-' + arm) / (receipt['label'] + '.stderr')).stat().st_size
    def normalize(value):
        if isinstance(value, dict):
            return {key: normalize(item) for key, item in value.items()}
        if isinstance(value, list):
            return [normalize(item) for item in value]
        if isinstance(value, str):
            return value.replace(str(ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake'), '$LAKE').replace(str(raw), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
        return value
    pool, seen = {}, {}
    def compress(value):
        if isinstance(value, dict):
            value = {key: compress(item) for key, item in value.items()}
        elif isinstance(value, list):
            value = [compress(item) for item in value]
        if isinstance(value, (dict, list)):
            key = json.dumps(value, sort_keys=True, separators=(',', ':'))
            if len(key) > 500:
                if key not in seen:
                    ref = 'value-' + str(len(pool)); seen[key] = ref; pool[ref] = value
                return {'$ref': seen[key]}
        return value
    normalized = normalize(records)
    record = dict(schema_version=1, records=compress(normalized), pool=pool,
                  provenance='Source/tool pins and every observation retained. Private path prefixes normalized; repeated structures pooled reversibly. Physical command timestamps, PIDs and CPU affinity omitted; labels, argv, exit and actual stderr bytes retained. This is not a new execution or timing run.')
    assert expand(record) == normalized
    args.output.write_text(json.dumps(record, indent=2) + '\n')


if __name__ == '__main__':
    main()
