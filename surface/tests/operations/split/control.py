"""Replay split completion, backing release, and late acknowledgement against the frozen receiver."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BODY = HERE.parent / 'composition'
sys.path.insert(0, str(HERE.parents[3]))
from surface.tests.operations.read_receiver import PROTOCOL, ignore_generation, replace_once, replay

CASES = json.loads((HERE / 'cases.json').read_text())
CLIENT = (BODY / 'finish.vive.in').read_text()
PROVIDER = PROTOCOL.read_text() + (BODY / 'driver.vive.inc').read_text()


def ordered(order):
    body = replace_once(CLIENT, 'pub fn fixture_finish', 'fn finish')
    receiver = (BODY / 'ordering-forward.vive.inc').read_text()
    return body + replace_once(receiver, '-> first second late', '-> ' + ' '.join(order))


def controls():
    rows = CASES['cases']
    yield 'typed', PROVIDER, CLIENT, rows
    for name in ('direct', 'direct-literal', 'compact'):
        client = (HERE / (name + '.vive')).read_text() + (HERE / 'forward.vive.inc').read_text()
        yield 'split-' + name, PROVIDER, client, rows
    for name, worker in [('direct', 'surface_finish'), ('compact', 'finish')]:
        body = (BODY / (name + '.vive')).read_text()
        forward = (BODY / 'forward.vive.inc').read_text().replace('surface_finish', worker)
        yield 'body-' + name, PROVIDER, body + forward, rows
    yield 'wrong-local-value', PROVIDER, replace_once(CLIENT, 'value: 0', 'value: 1'), rows
    yield 'accept-stale-target', ignore_generation(PROVIDER, 'take_target<P>'), CLIENT, rows
    yield 'accept-stale-ack', ignore_generation(PROVIDER, 'late_ack'), CLIENT, rows
    for case in json.loads((BODY / 'words.json').read_text())['cases']:
        client = replace_once(CLIENT, 'value: 0', f"value: {case['literal']}")
        yield case['id'], PROVIDER, client, [case]
    for case in json.loads((BODY / 'ordering.json').read_text())['cases']:
        yield case['id'], PROVIDER, ordered(case['return']), [case]
    # Both alternatives leave the backing and late duty untouched.
    client = replace_once(CLIENT, 'LateAck, target_first)', 'LateAck, target_first, fixture_choice)')
    client = replace_once(client, '  observed = 777', '  invoke fixture_choice(slot) else received\n'
                          '  received:\n  observed = 777')
    for edge in ('ok', 'err'):
        provider = PROVIDER + f'pub proc fixture_choice(slot:slice<word>) ok slot err slot\n  return {edge}\nend\n'
        yield 'helper-' + edge, provider, client, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True)
    count = sum(replay(out / key, provider, client, 'vive_split_observe', HERE / 'observer.c',
                       CASES, rows, CASES['mutants'].get(key, ()))
                for key, provider, client, rows in controls())
    print(f'{count} Reference observations and {2 * count} native calls, including denied allocations')


if __name__ == '__main__':
    main()
