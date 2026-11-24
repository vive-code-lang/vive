"""Extract accountant usage from a saved Claude Code JSON result."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from surface.authoring.resources.maintenance.meter import FIELDS, MODEL, NORMAL, audit, natural


def unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON key')
    return obj


def invalid_constant(_):
    raise ValueError('nonfinite JSON constant')


def normalize(raw, process_exit):
    """Keep only counts confirmed by the aggregate and the exact model row."""
    usage = dict.fromkeys(NORMAL.values())
    reasons = []
    result_is_error = None
    try:
        provider = json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant)
    except ValueError:
        reasons.append('missing-result' if not raw.strip() else 'invalid-json')
    else:
        if type(provider) is not dict or provider.get('type') != 'result' or type(provider.get('is_error')) is not bool:
            reasons.append('invalid-result')
        else:
            result_is_error = provider['is_error']
            checked = audit(provider)
            reasons.extend(checked['reasons'])
            if 'model-identity' not in reasons:
                model = provider['modelUsage'][MODEL]
                for aggregate_key, model_key in FIELDS.items():
                    name = NORMAL[aggregate_key]
                    aggregate_count = checked['usage'][name]
                    model_count = model.get(model_key)
                    if aggregate_count is None or not natural(model_count):
                        continue
                    if model_count == aggregate_count:
                        usage[name] = aggregate_count
                    elif 'usage-mismatch' not in reasons:
                        reasons.append('usage-mismatch')
    return dict(scope='claude-code-usage', model=MODEL, process_exit=process_exit,
                receipt_sha256=sha256(raw).hexdigest(), result_is_error=result_is_error,
                usage=usage, known_token_subtotal=sum(n for n in usage.values() if n is not None),
                metering_complete=all(n is not None for n in usage.values()), audit_reasons=reasons)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path, help='exact stdout from Claude Code --output-format json')
    parser.add_argument('--process-exit', type=int, required=True, help='observed Claude process exit status')
    parser.add_argument('--output', type=Path, required=True, help='new output path')
    args = parser.parse_args()
    try:
        raw = args.receipt.read_bytes()
        report = normalize(raw, args.process_exit)
        with args.output.open('x') as output:
            output.write(json.dumps(report, indent=2)+'\n')
    except OSError as error:
        parser.error(str(error))
    return 0 if report['metering_complete'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
