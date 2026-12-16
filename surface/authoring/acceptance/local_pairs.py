"""Compare independent local inference tapes without publishing token IDs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from .accounting import natural, require
from .glm_pairs import CASES
from .receipt import decode


PINS = ('weights', 'tokenizer', 'template', 'backend', 'settings')


def digest(value):
    return type(value) is str and re.fullmatch('[0-9a-f]{64}', value)


def validate(tape, role):
    require(tape['role'] == role, 'wrong capture role')
    pins = tape['pins']
    require(type(pins) is dict and pins.keys() == set(PINS) and all(map(digest, pins.values())),
            'pin weights, tokenizer, template, backend and settings by SHA-256')
    require(tape['persistent_cache'] is False and tape['speculative'] is False,
            'this control requires cold, non-speculative execution')
    cases = tape['cases']
    require(type(cases) is dict and cases.keys() == set(CASES), 'incomplete preflight inventory')
    seen = set()
    for case in CASES:
        row = cases[case]
        request = row['request_sha256']
        require(digest(request) and request not in seen, 'missing or reused request identity')
        seen.add(request)
        require(type(row['exit']) is int and (row['exit'] != 0) == (case == 'interruption'),
                f'{case}: wrong process disposition')
        require(type(row['settled']) is bool, f'{case}: missing final meter state')
        for field in ('prompt_ids', 'sampled_ids'):
            ids = row[field]
            require(type(ids) is list and all(map(natural, ids)), f'{case}: invalid {field}')
        require(row['prompt_ids'], f'{case}: empty prompt')
        if case != 'interruption':
            require(row['sampled_ids'] and row['settled'], f'{case}: incomplete generation')
    require(cases['generation']['prompt_ids'] == cases['repeat']['prompt_ids'], 'repeat changed the prompt')
    require(cases['repair']['prompt_ids'] != cases['generation']['prompt_ids'], 'repair reused the cold prompt')


def audit(directory):
    raw = [(directory / name).read_bytes() for name in ('runner.json', 'meter.json')]
    runner, meter = map(decode, raw)
    validate(runner, 'runner')
    validate(meter, 'meter')
    require(runner['pins'] == meter['pins'], 'configuration mismatch')
    results = {}
    for case in CASES:
        left, right = runner['cases'][case], meter['cases'][case]
        require(left['request_sha256'] == right['request_sha256'], f'{case}: unrelated requests')
        disputed = [key for key in ('prompt_ids', 'sampled_ids', 'exit', 'settled') if left[key] != right[key]]
        complete = not disputed and left['settled'] and bool(left['sampled_ids'])
        counts = {side: {'input': len(row['prompt_ids']), 'output': len(row['sampled_ids'])}
                  for side, row in [('runner', left), ('meter', right)]}
        results[case] = dict(observed=counts, disputed=disputed, complete=complete,
                             usage=dict(**counts['runner'], cache_create=0, cache_read=0) if complete else None)
    return dict(scope='local-id-preflight', pins=runner['pins'],
                receipt_sha256=[sha256(data).hexdigest() for data in raw], cases=results,
                complete=all(row['complete'] for row in results.values()),
                independent_capture_established=False, language_acceptance_established=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        report = audit(args.directory)
        with args.output.open('x') as out:
            json.dump(report, out, indent=2)
            out.write('\n')
    except (ValueError, TypeError, OSError, KeyError) as error:
        parser.error(str(error))
    return 0 if report['complete'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
