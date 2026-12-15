"""Compare paired GLM CLI and gateway counters without assigning billable usage."""
import argparse
import json
from pathlib import Path
import re

from .accounting import natural, require
from .glm_receipt import MODEL, inspect_receipt
from .receipt import decode

CASES = ('generation', 'repeat', 'repair', 'interruption')


def compare(cli, gateway, raw):
    """Both operators supply a digest of the same gateway-confirmed request key."""
    for side in (cli, gateway):
        require(type(side) is dict and type(side['process_exit']) is int, 'invalid process receipt')
        require(side['model'] == MODEL, 'model mismatch')
        require(type(side['version']) is str and side['version'].strip(), 'missing version')
    correlation = gateway['request_sha256']
    require(type(correlation) is str and re.fullmatch('[0-9a-f]{64}', correlation)
            and correlation == cli['request_sha256'], 'unpaired request')
    inspected = inspect_receipt(raw, gateway['process_exit'])
    require(inspected['receipt_sha256'] == gateway['receipt_sha256'], 'response digest mismatch')
    prompt = inspected['reported_details']['prompt_tokens_details']
    observed = dict(input_tokens=inspected['reported_totals']['prompt_tokens'],
                    cached_input_tokens=prompt['cached_tokens'],
                    cache_write_tokens=prompt['created_cache_tokens'],
                    output_tokens=inspected['reported_totals']['completion_tokens'],
                    reasoning_output_tokens=inspected['reported_details']['completion_tokens_details']['reasoning_tokens'])
    counters = cli['counters']
    require(type(counters) is dict and counters.keys() == observed.keys(), 'invalid CLI counter inventory')
    require(all(v is None or natural(v) for v in counters.values()), 'invalid CLI counter')
    unknown = sorted(k for k in observed if observed[k] is None or counters[k] is None)
    disputed = sorted(k for k in observed if k not in unknown and observed[k] != counters[k])
    return dict(cli_exit=cli['process_exit'], gateway_exit=gateway['process_exit'],
                gateway=observed, cli=counters, disputed=disputed, unknown=unknown,
                gateway_reasons=inspected['audit_reasons'],
                counters_match=not unknown and not disputed and inspected['counter_checks_passed'])


def audit(directory):
    def read(name):
        return decode((directory / name).read_bytes())

    cli, gateway = read('cli.json'), read('gateway.json')
    require(type(cli) is dict and type(gateway) is dict and cli.keys() == gateway.keys() == set(CASES),
            'expected generation, repeat, repair and interruption')
    cases = {}
    requests = set()
    responses = set()
    for case in CASES:
        raw = (directory / (case + '.json')).read_bytes()
        row = cases[case] = compare(cli[case], gateway[case], raw)
        requests.add(gateway[case]['request_sha256'])
        responses.add(gateway[case]['receipt_sha256'])
        if case == 'interruption':
            require(row['cli_exit'] != 0, 'interruption must have a nonzero CLI exit')
        else:
            require(row['cli_exit'] == row['gateway_exit'] == 0, 'unsuccessful completed request')
    require(len(requests) == len(CASES), 'reused request identity')
    require(len(responses) == len(CASES), 'reused gateway response')
    for side in (cli, gateway):
        require(len({row['version'] for row in side.values()}) == 1, 'version changed during preflight')
    cold = cases['generation']['gateway']['cached_input_tokens'] == 0
    hit = bool(cases['repeat']['gateway']['cached_input_tokens'])
    return dict(scope='paired-counter-preflight', cases=cases, cache_hit_observed=hit, cold_observed=cold,
                complete=cold and hit and all(row['counters_match'] for row in cases.values()),
                disjoint_usage_established=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        result = audit(args.directory)
        with args.output.open('x') as out:
            json.dump(result, out, indent=2)
            out.write('\n')
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))
    return 0 if result['complete'] else 2


if __name__ == '__main__':
    raise SystemExit(main())
