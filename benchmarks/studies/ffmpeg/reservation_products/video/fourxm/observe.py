#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure the original 4XM resident AVCodec and whole file/stdin process boundaries."""
import argparse
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
sys.path.insert(0, str(HERE.parents[2]/'video'))
from host import activity, host, idle_enough, ticks
from reservation_products import studies
from reservation_products.video.fourxm.driver import FILMS, film, reference, whole
from run import Products


def populations(args, out, arms, family="fourxm"):
    if args.actors:
        root = args.actors.resolve()
        movies = {name: root/(name+'.4xm') for name in FILMS if name != 'ifr2'}
        return [(origin, {arm: root/origin/arm for arm in arms}, movies, root/origin/'gold')
                for origin in ('git', 'official')]
    study = studies()[family]
    overrides = {name: Path(path).resolve() for name, path in (v.split('=', 1) for v in args.input)}
    products = Products(args.cache.resolve(), {}, overrides, None)
    needed = {'version2' if name == 'ifr2' else name for name in args.film}
    movies = {name: film(study, products, name) for name in needed}
    gold = out/'references'
    gold.mkdir(parents=True, exist_ok=True)
    for name in args.film:
        reference(study, products, gold, name, movies['version2' if name == 'ifr2' else name])
    return [('public', {arm: study.exe(products, arm).parent for arm in arms}, movies, gold)]


def child(command, feed, cwd=None):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.perf_counter_ns()
    proc = subprocess.Popen(list(map(str, command)), stdin=subprocess.PIPE if feed is not None else subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd)
    cpu = sorted(os.sched_getaffinity(proc.pid))
    output, errors = proc.communicate(feed)
    elapsed = time.perf_counter_ns()-start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if proc.returncode:
        raise RuntimeError(f'4XM child returned {proc.returncode}: {errors.decode(errors="replace")[-600:]}')
    user = round((after.ru_utime-before.ru_utime)*1e9)
    system = round((after.ru_stime-before.ru_stime)*1e9)
    return output, {'affinity': cpu, 'process_wall_ns': elapsed, 'process_cpu_ns': user+system,
                    'user_cpu_ns': user, 'system_cpu_ns': system, 'output_bytes': len(output),
                    'stderr_bytes': len(errors), 'minor_faults': after.ru_minflt-before.ru_minflt,
                    'major_faults': after.ru_majflt-before.ru_majflt,
                    'voluntary_switches': after.ru_nvcsw-before.ru_nvcsw,
                    'involuntary_switches': after.ru_nivcsw-before.ru_nivcsw}


def trial(directory, movie, name, mode, gold, expected, feed, repeats):
    packets, frames, size, fmt, bad = FILMS[name]
    if mode == 'resident':
        command = [directory/'resident', movie, 'ifr2' if name == 'ifr2' else 'all', repeats,
                   gold, 'ordinary', bad]
    else:
        command = whole(directory/'ffmpeg', 'pipe:0' if mode == 'stdin' else movie, fmt)
    data, sample = child(command, feed)
    if mode == 'resident':
        fields = data.split()
        values = {key.decode(): int(value) for key, value in zip(fields[::2], fields[1::2])}
        found = tuple(values[k] for k in ('packets','frames','pixel_bytes','rejected'))
        if found != (packets*repeats, frames*repeats, size*repeats, int(bad >= 0)*repeats):
            raise ValueError(f'{name} changed packet, frame, pixel or refusal counts')
        sample.update(operation_ns=values['wall_ns'], operation_cpu_ns=values['cpu_ns'],
                      frames=values['frames'], packets=values['packets'], rejected=values['rejected'])
    else:
        if data != expected:
            raise ValueError(f'{name}/{mode} changed a complete decoded frame')
        sample.update(operation_ns=sample['process_wall_ns'], operation_cpu_ns=sample['process_cpu_ns'], frames=frames)
    return sample


def balanced(arms, seeds, rounds, siblings, sample):
    first = {arm: sample(arm) for arm in arms}
    groups = []
    for seed in seeds:
        order = list(arms)
        random.Random(seed).shuffle(order)
        accepted = 0
        while accepted < rounds:
            offset = accepted % len(order)
            current = order[offset:]+order[:offset]
            initial = ticks(siblings)
            samples = {arm: sample(arm) for arm in current}
            usage = activity(initial, ticks(siblings))
            good = idle_enough(usage, 1.0)
            groups.append({'seed': seed, 'order': current, 'accepted': good, 'sibling': usage, 'samples': samples})
            accepted += int(good)
    return {'qualification': first, 'groups': groups}


def clock(args, out):
    arms = tuple(studies()[args.family].manifest['arms']) if args.source_series else ('stock', 'predict', 'guard', 'intra')
    metadata = host(args.cpu, 'clang-18')
    result = {'host': metadata, 'source': 'restored original programs' if args.actors else 'public source rebuild',
              'resident_repetitions': args.resident_repeats, 'ifr2_repetitions': args.ifr2_repeats, 'cases': {}}
    os.sched_setaffinity(0, {args.cpu})
    for origin, programs, movies, root in populations(args, out, arms, args.family):
        for name in args.film:
            movie = movies['version2' if name == 'ifr2' else name]
            gold = root/(name+'.raw')
            expected = gold.read_bytes()
            repeats = args.ifr2_repeats if name == 'ifr2' else args.resident_repeats
            modes = ('resident',) if args.source_series or name == 'ifr2' else ('resident', 'file', 'stdin')
            for mode in modes:
                feed = movie.read_bytes() if mode == 'stdin' else None
                def sample(arm):
                    return trial(programs[arm], movie, name, mode, gold, expected, feed, repeats)
                result['cases'][origin+'/'+name+'/'+mode] = balanced(arms, args.seed, args.rounds, metadata['siblings'], sample)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    parser.add_argument('--actors', type=Path, help='original R41 actors directory with git/, official/ and the three films')
    parser.add_argument('--input', action='append', default=[], metavar='FILM=PATH')
    parser.add_argument('--film', choices=FILMS, action='append')
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--family', choices=('fourxm','fourxm-copy'), default='fourxm')
    parser.add_argument('--source-series', action='store_true', help='measure every public source stage on the resident decoder')
    parser.add_argument('--rounds', type=int, default=2)
    parser.add_argument('--seed', type=int, action='append')
    parser.add_argument('--resident-repeats', type=int, default=2)
    parser.add_argument('--ifr2-repeats', type=int, default=8)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    args.source_series = args.source_series or args.family == 'fourxm-copy'
    if args.source_series and args.actors:
        parser.error('--source-series uses the public registered products')
    args.film = args.film or list(FILMS)
    args.seed = args.seed or [17]
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = clock(args, out)
    (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(len(report['cases']), '4XM registered process and resident clock cells')


if __name__ == '__main__':
    main()
