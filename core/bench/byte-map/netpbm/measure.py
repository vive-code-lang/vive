"""Repeat the three-arm schedule using the registered FFmpeg decoder's measurement driver."""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations
import json
import os
from pathlib import Path
import random
import time


ARMS = ('stock', 'baseline', 'candidate')


def measure(args):
    experiment = json.loads((Path(__file__).with_name('setup.json')).read_text())
    experiment = {k: experiment[k] for k in ('base', 'candidate', 'port', 'client_source', 'groups',
                                              'orders_per_permutation', 'seed', 'cases', 'repetitions')}
    experiment.update(cpu=args.cpu, sibling=args.sibling, driver=str(args.driver.resolve()),
                      machine=os.uname().machine)
    spec = spec_from_file_location('registered_decoder', args.driver.resolve())
    timing = module_from_spec(spec)
    spec.loader.exec_module(timing)
    assert os.sched_getaffinity(0) == {args.cpu} and os.getpriority(os.PRIO_PROCESS, 0) == 19
    timing.host.check_pair(args)
    args.out.mkdir()
    (args.out / 'setup.json').write_text(json.dumps(experiment, indent=2) + '\n')
    cells = [(case, mode) for case in experiment['cases'] for mode in ('resident', 'cli')]
    raw = {c['key']: (args.work / (c['key'] + '.raw')).read_bytes() * c['cli_frames']
           for c in experiment['cases']}
    context = {}
    original_child = timing.host.child

    def append(name, entry):
        with (args.out / (name + '.jsonl')).open('a') as stream:
            stream.write(json.dumps(entry, separators=(',', ':')) + '\n')

    def launch(command):
        start = time.time_ns()
        proc, body = original_child(command)
        proc.update(start_ns=start, end_ns=time.time_ns(), exit=0)
        append('children', dict(**context, argv=list(map(str, command)), proc=proc))
        return proc, body

    timing.host.child = launch
    for case, mode in cells:
        for arm in ARMS:
            context.update(group='warm', case=case['key'], mode=mode, arm=arm)
            data = timing.observe(args, case, arm, mode, 1, raw[case['key']] if mode == 'cli' else None)
            append('warm', dict(**context, observation=data))
    rng = random.Random(experiment['seed'])
    orders = list(permutations(ARMS))
    schedules = {}
    for case, mode in cells:
        schedules[case['key'], mode] = [order for _ in range(experiment['orders_per_permutation'])
                                        for order in rng.sample(orders, len(orders))]
    for group in range(experiment['groups']):
        for case, mode in rng.sample(cells, len(cells)):
            key = case['key']
            n = experiment['repetitions'][key + '/' + mode]
            order = schedules[key, mode][group]
            attempt = 0
            while True:
                attempt += 1
                samples = {}
                for arm in order:
                    context.update(group=group, case=key, mode=mode, arm=arm, attempt=attempt)
                    samples[arm] = timing.observe(args, case, arm, mode, n, raw[key] if mode == 'cli' else None)
                health = timing.host.admission(samples)
                append('groups', dict(case=key, mode=mode, group=group, order=order,
                                      attempt=attempt, **health, arms=samples))
                if health['narrow']:
                    raise RuntimeError(('new owner on measured pair', health['narrow']))
                if health['accepted']:
                    break


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('driver', 'work', 'out', *ARMS):
        parser.add_argument('--' + arg, required=True, type=Path)
    for arg in ('cpu', 'sibling'):
        parser.add_argument('--' + arg, required=True, type=int)
    measure(parser.parse_args())
