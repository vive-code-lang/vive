"""Time the original registered input-feed and output-drain phases separately."""
from functools import partial
import gzip
import json
from pathlib import Path
from statistics import median

from model import Job
from reservation_products.filters.common import ORIGINS, readings, requested
from reservation_products.filters.registered import build
from reservation_products.guest import Case, Region

SHAPES = [('u8-stereo', 'u8', 2, 0), ('float-stereo', 'flt', 2, 2),
          ('planar-float-stereo', 'fltp', 2, 4), ('s16-stereo', 's16', 2, 18),
          ('s16-six-channel', 's16', 6, 20), ('planar-s64-eight-channel', 's64p', 8, 22)]
ARMS = ('stock', 'initial', 'chunks', 'groups', 'words')


def clock(path, phase):
    warmup, *samples = readings(path)
    feed, drain = zip(*samples)
    return {'operation_ns': median(feed if phase == 'feed' else drain),
            'feed_ns': list(feed), 'drain_ns': list(drain), 'warmup_ns': list(warmup)}


def make_job(study, products, name, origin, phase, parameters):
    fmt, channels, samples, frames, rounds, seed = parameters
    cmd = {arm: [study.exe(products, origin+'-'+arm), *parameters] for arm in ARMS}
    proof = {arm: [study.exe(products, origin+'-'+arm+'-proof'), fmt, channels, samples, 2, 1, seed]
             for arm in ARMS}
    return Job(name, cmd, Path.read_bytes, frames, 'registered audio frames',
               inner_timer=partial(clock, phase=phase), operation_units=frames, qualification=proof)


def jobs(study, products, work):
    result = []
    for origin in ORIGINS:
        for label, fmt, channels, seed in SHAPES:
            for samples in (257, 1024):
                for phase in ('feed', 'drain'):
                    name = f'{origin}-{phase}-{label}-{samples}'
                    if requested(products, name):
                        result.append(make_job(study, products, name, origin, phase,
                                               [fmt, channels, samples, 24, 4, seed]))
    if products.requested_jobs and any('-full-' in name for name in products.requested_jobs):
        history = json.loads(gzip.decompress((study.directory/'historical-linux.json.gz').read_bytes()))
        labels = {(fmt, channels): label for label, fmt, channels, _ in SHAPES}
        for key in ('words257', 'words1024'):
            for row in history[key]:
                if row['arm'] != 'stock':
                    continue
                fmt, channels, samples, *_ = row['params']
                for phase in ('feed', 'drain'):
                    name = f"{row['origin']}-full-{phase}-{labels[fmt,channels]}-{samples}-block-{row['block']}"
                    if requested(products, name):
                        result.append(make_job(study, products, name, row['origin'], phase, row['params']))
    return result


def guest_cases(study, products, work, requested=None):
    wanted = products.requested_jobs if requested is None else requested
    result = []
    for origin in ORIGINS:
        for label, fmt, channels, seed in SHAPES:
            if label not in ('s16-stereo', 'planar-float-stereo', 'planar-s64-eight-channel'):
                continue
            name = f'{origin}-{label}-257'
            if not wanted or name in wanted:
                commands = {arm: [study.exe(products, origin+'-'+arm+'-proof'), fmt, channels,
                                  257, 24, 1, seed] for arm in ARMS}
                result.append(Case(name, commands, Region.callback('areverse_request_frame'),
                                   24, 'drained audio frames',
                                   services=('vive_reverse_samples', 'vive_reverse_plane_bytes',
                                             'vive_reverse_output', 'ff_filter_frame')))
    return result
