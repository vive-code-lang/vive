"""Normalize private paths and losslessly pool repeated observed text."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def expand(record):
    def visit(value):
        if isinstance(value, dict):
            if set(value) == {'text_ref'}:
                return record['texts'][value['text_ref']]
            return {k: visit(v) for k, v in value.items()}
        if isinstance(value, list):
            return [visit(v) for v in value]
        return value
    return visit(record['measurement'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--failed-attempt', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    original = json.loads(args.input.read_text())
    assert original['status'] == 'passed'
    lake = original['first_compiled_workflow']['commands'][0]['command'][-1]
    # The experiment deliberately uses only these ignored artifact locations.
    replacements = [(lake, '$LAKE'),
                    (str(ROOT / '.local/declaration-query'), '$RUNS'),
                    (str(ROOT / '.local/declaration-workflows'), '$WORKFLOWS'),
                    (str(ROOT), '$VIVE_ROOT')]

    def normalize(value):
        if isinstance(value, dict):
            return {k: normalize(v) for k, v in value.items()}
        if isinstance(value, list):
            return [normalize(v) for v in value]
        if isinstance(value, str):
            for old, new in replacements:
                value = value.replace(old, new)
        return value

    texts, indices = {}, {}

    def pool(value):
        if isinstance(value, dict):
            return {k: pool(v) for k, v in value.items()}
        if isinstance(value, list):
            return [pool(v) for v in value]
        if isinstance(value, str) and len(value) > 500:
            if value not in indices:
                key = f'text-{len(texts):03}'
                texts[key] = value
                indices[value] = key
            return {'text_ref': indices[value]}
        return value

    normalized = normalize(original)
    record = dict(schema_version=1, measurement=pool(normalized), texts=texts,
                  failed_attempt=normalize(json.loads(args.failed_attempt.read_text())),
                  provenance='Exact measurement fields retained; private path prefixes normalized; repeated long text pooled losslessly. This transformation is not a new timing run.')
    assert expand(record) == normalized
    args.output.write_text(json.dumps(record, indent=2) + '\n')


if __name__ == '__main__':
    main()
