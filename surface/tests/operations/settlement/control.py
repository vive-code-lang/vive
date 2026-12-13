"""Settle a late acknowledgement and check the observed generation and resource release."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
GENERATION = HERE / 'generation'
AMBIENT = HERE / 'nested/ambient'
sys.path.insert(0, str(HERE.parents[3]))
from surface.tests.operations.read_receiver import PROTOCOL, edit_procedure, ignore_generation, replace_once, replay


def sources(fixture, *, core=False):
    provider = PROTOCOL.read_text()
    if fixture != HERE:
        provider += (fixture / 'provider.vive.inc').read_text()
    receiver = GENERATION if fixture == GENERATION else HERE
    provider += (receiver / 'driver.vive.inc').read_text()
    if core:
        client = (fixture / 'direct.vive').read_text()
    else:
        client = (receiver / 'finish.vive.in').read_text()
        if fixture == AMBIENT:
            client = replace_once(client, 'late_ack, recycle)', 'late_ack, recycle, fixture_measure_root)')
            client = replace_once(client, '  if try invoke recycle(..)', '''  invoke fixture_measure_root(slot, size) else measured
  measured:
  drop(size)
  if try invoke recycle(..)''')
    return provider, client + (receiver / 'forward.vive.inc').read_text()


def refuse(provider, procedures):
    for name in procedures:
        provider = edit_procedure(provider, name, lambda body: replace_once(body, '  return ok', '  return err'))
    return provider


def controls(fixture, corpus):
    provider, client = sources(fixture)
    _, direct = sources(fixture, core=True)
    yield 'typed', provider, client, ()
    yield 'direct', provider, direct, ()
    for name, different in corpus['admitted_policy_mutants'].items():
        if name == 'accept-stale-ack':
            yield name, ignore_generation(provider, 'late_ack'), client, different
        elif name == 'constant-generation':
            yield name, provider, replace_once(client, 'return 1, following', 'return 1, 1'), different
        else:
            yield name, provider, replace_once(client, 'return 1', 'return 0'), different
    if fixture == AMBIENT:
        changed = refuse(provider, ['fixture_measure_root'])
        yield 'measure-refuses', changed, client, ()
        yield 'direct-measure-refuses', changed, direct, ()
        return

    cases = json.loads((HERE / 'nested/continuations.json').read_text())
    for profile in cases['profiles']:
        if profile['generation'] != (fixture == GENERATION):
            continue
        changed = refuse(provider, profile['procedures_return_err'])
        yield profile['id'], changed, client, ()
        yield 'direct-' + profile['id'], changed, direct, ()
        for wrong in cases['mutation_controls']:
            if wrong['profile'] != profile['id']:
                continue
            if wrong['id'] == 'wrong-close-refusal-result':
                body = replace_once(client, 'invoke close_ready(slot, next) else closed\n    closed:\n    return 1',
                                    'if try invoke close_ready(slot, next) return 1\n    return 0')
            else:
                body = replace_once(client, 'following) else close', 'following) -> close, erased\n'
                                    '    erased:\n    following = 0')
            yield wrong['id'], changed, body, wrong['different_cases']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    out = parser.parse_args().artifacts.resolve()
    out.mkdir(parents=True)
    count = 0
    for fixture in (HERE, GENERATION, AMBIENT):
        receiver = GENERATION if fixture == GENERATION else HERE
        corpus = json.loads((receiver / 'cases.json').read_text())
        for key, provider, client, different in controls(fixture, corpus):
            count += replay(out / fixture.name / key, provider, client, 'vive_settle_observe',
                            receiver / 'observer.c', corpus, corpus['cases'], different)
    print(f'{count} Reference observations and {2 * count} native calls, including denied allocations')


if __name__ == '__main__':
    main()
