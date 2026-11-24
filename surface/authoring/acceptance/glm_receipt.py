"""Inspect saved nonstreaming GLM gateway receipts for metering preflight."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from surface.authoring.acceptance.accounting import natural
from surface.authoring.acceptance.receipt import decode


MODEL = 'vllm/GLM-5.3-NVFP4'
TOTAL_FIELDS = ('prompt_tokens', 'completion_tokens', 'total_tokens')
DETAIL_FIELDS = {
    'prompt_tokens_details': ('cached_tokens', 'created_cache_tokens'),
    'completion_tokens_details': ('reasoning_tokens',),
}
FINISH_REASONS = ('stop', 'length', 'content_filter', 'tool_calls', 'function_call')


def inspect_receipt(raw, process_exit):
    totals = dict.fromkeys(TOTAL_FIELDS)
    details = {bucket: dict.fromkeys(fields) for bucket, fields in DETAIL_FIELDS.items()}
    reasons = []
    model_matches = None
    reported_fingerprint_sha256 = None
    finish_reason = None
    try:
        response = decode(raw)
    except ValueError:
        reasons.append('missing-response' if not raw.strip() else 'invalid-json')
    else:
        if type(response) is not dict or response.get('object') != 'chat.completion' or 'error' in response:
            reasons.append('invalid-completion')
        else:
            model_matches = response.get('model') == MODEL
            choices = response.get('choices')
            if (type(choices) is list and len(choices) == 1 and type(choices[0]) is dict
                    and choices[0].get('finish_reason') in FINISH_REASONS):
                finish_reason = choices[0]['finish_reason']
            if not model_matches:
                reasons.append('model-identity')
            if finish_reason is None:
                reasons.append('unfinished-completion')
            if not reasons:
                fingerprint = response.get('system_fingerprint')
                if (type(fingerprint) is str and fingerprint.isascii()
                        and fingerprint.isprintable() and fingerprint.strip()):
                    reported_fingerprint_sha256 = sha256(fingerprint.encode('ascii')).hexdigest()
                check_counters(response.get('usage'), totals, details, reasons)
    return dict(scope='glm-chat-metering-preflight', expected_model=MODEL,
                gateway_model_matches=model_matches, finish_reason=finish_reason,
                reported_fingerprint_sha256=reported_fingerprint_sha256,
                process_exit=process_exit, receipt_sha256=sha256(raw).hexdigest(),
                reported_totals=totals, reported_details=details,
                counter_checks_passed=not reasons, audit_reasons=reasons)


def check_counters(usage, totals, details, reasons):
    if type(usage) is not dict or not all(natural(usage.get(field)) for field in TOTAL_FIELDS):
        reasons.append('missing-or-invalid-totals')
        return
    if usage['prompt_tokens'] + usage['completion_tokens'] != usage['total_tokens']:
        reasons.append('inconsistent-total')
        return
    totals.update((field, usage[field]) for field in TOTAL_FIELDS)
    for bucket, fields in details.items():
        values = usage.get(bucket)
        parent = totals[bucket.removesuffix('_details')]
        for field in fields:
            value = values.get(field) if type(values) is dict else None
            name = field.replace('_', '-')
            if not natural(value):
                reasons.append('missing-or-invalid-' + name)
            elif value > parent:
                reasons.append('exceeds-parent-' + name)
            else:
                fields[field] = value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt', type=Path, help='exact nonstreaming chat response body')
    parser.add_argument('--process-exit', type=int, required=True, help='observed request process exit status')
    parser.add_argument('--output', type=Path, required=True, help='new output path')
    args = parser.parse_args()
    try:
        report = inspect_receipt(args.receipt.read_bytes(), args.process_exit)
        with args.output.open('x') as output:
            output.write(json.dumps(report, indent=2)+'\n')
    except OSError as error:
        parser.error(str(error))
    return 0 if report['counter_checks_passed'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
