"""Replay fixed result order and a same-path provider edit through the original C observer."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[6]))
from surface.tests.operations.read_receiver import PROTOCOL, compile_host, replace_once, write_pair
from surface.tests.operations.settlement.control import refuse
from surface.tools.native_frontend import request

# Used by the historical transcript readers.
PROFILES={'clang_O0':['-O0'],'clang_O2':['-O2'],
    'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
ENVIRONMENT={'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'}

PROVIDER = PROTOCOL.read_text() + (HERE / 'driver.vive.inc').read_text()
PAIR = (HERE / 'pair.vive.in').read_text()
FORWARD = (HERE / 'forward.vive.inc').read_text()
HEADER = PAIR[:PAIR.index('  invoke fixture_pair')]
CASES = json.loads((HERE / 'cases.json').read_text())
ROW = json.loads((HERE.parent / 'row/cases.json').read_text())
ORDER = json.loads((HERE.parent / 'integration/provider-order.json').read_text())


def provider_cases(out):
    client = PAIR + FORWARD
    write_pair(out, PROVIDER, client)
    emitted = request('emit-core-export', path=out / 'client.vive', entry='fixture_finish', outputDir=out)['core']
    (out / 'original.vive.in').write_text(emitted)
    for case in ORDER['variants']:
        provider = PROVIDER
        if case['reordered']:
            provider = replace_once(provider, 'left?:word, right?:word', 'right?:word, left?:word')
        if case['helper_exit'] == 'err':
            provider = refuse(provider, ['fixture_pair'])
        if case['initial_exit'] == 'err':
            provider = refuse(provider, ['close_ready'])
        source = emitted if case['emission'] == 'reuse-before' else client
        yield case['id'], provider, source, dict(ok=case['initial_exit'] == 'ok', words=case['words'])


def rows():
    assignments = '  first = 1\n  second = 2\n'
    simple = HEADER + assignments
    yield 'original', PROVIDER, simple + FORWARD, CASES['ordinary_success']
    permuted = HEADER + '  second = 2\n  first = 1\n'
    yield 'assignments', PROVIDER, permuted + FORWARD, CASES['ordinary_success']
    renamed = simple.replace('first', 'zeta')
    yield 'rename', PROVIDER, renamed + FORWARD, CASES['ordinary_success']
    crossed = replace_once(renamed, '-> zeta second', '-> second zeta')
    yield 'crossed', PROVIDER, crossed + FORWARD, dict(ok=True, words=ROW['crossing_words'])
    yield 'wrong-values', PROVIDER, HEADER + '  return 2, 1\n' + FORWARD, CASES['admitted_wrong_policy']['observed']
    yield 'refused', refuse(PROVIDER, ['close_ready']), simple + FORWARD, CASES['ordinary_refusal']

    branch = HEADER + '  if try invoke fixture_pair(..) return left, right\n  return 13, 19\n'
    refused = refuse(PROVIDER, ['fixture_pair'])
    for key, provider, body in [
        ('success_words', PROVIDER, branch),
        ('child_refusal_words', refused, branch),
        ('wrong_success_words', PROVIDER, replace_once(branch, 'left, right', 'right, left')),
        ('wrong_child_words', refused, replace_once(branch, '13, 19', '19, 13')),
    ]:
        yield key, provider, body + FORWARD, dict(ok=True, words=ROW['distinct_branches'][key])


def reference(path):
    return request('run', path=path, entry='fixture_observe', inputs=[])['observation']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    out = parser.parse_args().artifacts.resolve()
    out.mkdir(parents=True)
    count = 0
    with (out / 'observations.jsonl').open('w') as results:
        for group in [provider_cases(out), rows()]:
            for key, provider, client, expected in group:
                path = write_pair(out, provider, client)
                observed = reference(path)
                host = compile_host(path, 'fixture_observe', 'vive_order_observe', HERE / 'observer.c')
                native = json.loads(subprocess.check_output([host]))
                results.write(json.dumps(dict(case=key, reference=observed, native=native)) + '\n')
                want = dict(status='ok', result=expected['words']) if expected['ok'] else dict(status='err', result=None)
                assert observed == want and native == expected, (key, observed, native)
                count += 1
    print(f'{count} ordered result cases matched in Reference and native execution')


if __name__ == '__main__':
    main()
