"""Interleave fresh CLI and real package builds from two checkouts on the same host."""
import argparse
import json
from pathlib import Path
from random import Random
from statistics import median
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from measure import commands, cpu, package_stages, save, timed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('before','after','fixtures','output'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--rounds',type=int,default=11)
    args = p.parse_args()
    checkouts = {'before':args.before.resolve(), 'after':args.after.resolve()}
    fixture = args.fixtures.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    recipes = {arm:commands(repo,fixture) for arm,repo in checkouts.items()}
    stages = list(recipes['before'])
    data = {key:[] for key in stages}
    data.update({key:[] for key in ('cold','noop','edit')})
    rng = Random(5620)
    for trial in range(1 + args.rounds):
        units = [*stages,'package']
        rng.shuffle(units)
        for stage in units:
            arms = list(checkouts)
            if rng.getrandbits(1):
                arms.reverse()
            observation = {}
            for arm in arms:
                if stage == 'package':
                    dest = out/f'build-{trial}-{arm}'
                    dest.mkdir()
                    records = package_stages(checkouts[arm],fixture,dest,1)
                    for record in records:
                        observation.setdefault(record['stage'],{})[arm] = record
                else:
                    ns, _ = timed(recipes[arm][stage])
                    observation[arm] = ns
            if trial:
                if stage == 'package':
                    for key,records in observation.items():
                        data[key].append(records)
                else:
                    data[stage].append(observation)
    save(out/'compile-paired.json',dict(cpu=cpu(),rounds=args.rounds,stages=data))
    for stage,records in data.items():
        def ns(record,arm):
            value=record[arm]
            return value['wall_ns'] if stage in ('cold','noop','edit') else value
        print(stage,*[round(median(ns(r,arm) for r in records)/1e6,3) for arm in checkouts],
              round(median(ns(r,'after')/ns(r,'before') for r in records),3))


if __name__=='__main__':
    main()
