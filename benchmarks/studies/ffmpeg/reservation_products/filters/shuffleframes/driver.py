"""The registered frame-group clock and its four-group Callgrind region."""
from pathlib import Path

from model import Job
from reservation_products.filters.common import ORIGINS, requested
from reservation_products.filters.registered import build
from reservation_products.guest import Case, Region

SHAPES = [('yuv-swap', 'yuv420p', 160, 96, '1|0'),
          ('yuv-duplicate-drop', 'yuv420p', 160, 96, '2|2|-1'),
          ('rgb-duplicate-drop', 'rgb24', 640, 480, '2|2|-1'),
          ('rgb-reverse-sixteen', 'rgb24', 640, 480, '|'.join(map(str, range(15, -1, -1))))]
ARMS = ('stock', 'base', 'release', 'reserve')
HELD = Region('registered shuffle groups after four warm-up groups', ('--collect-atstart=no',))


def clock(path):
    groups, inputs, outputs, thread, wall = map(int, path.read_text().split())
    return {'operation_ns': thread, 'thread_ns': thread, 'wall_ns': wall,
            'thread_ns_per_group': thread/groups, 'wall_ns_per_group': wall/groups,
            'groups': groups, 'inputs': inputs, 'outputs': outputs}


def commands(study, products, origin, suffix, args):
    return {arm: [study.exe(products, origin+'-'+arm+suffix), *args] for arm in ARMS}


def jobs(study, products, work):
    result = []
    for origin in ORIGINS:
        for label, *shape in SHAPES:
            name = origin+'-thread-'+label
            if requested(products, name):
                result.append(Job(name, commands(study, products, origin, '', [*shape, 128]),
                                  Path.read_bytes, 128, 'registered shuffle groups',
                                  inner_timer=clock, operation_units=128,
                                  qualification=commands(study, products, origin, '-proof', [*shape, 1])))
    return result


def counts(path):
    return b' '.join(path.read_bytes().split()[:3])


def guest_cases(study, products, work, requested=None):
    wanted = products.requested_jobs if requested is None else requested
    result = []
    for origin in ORIGINS:
        for label, *shape in SHAPES:
            name = origin+'-thread-'+label
            if not wanted or name in wanted:
                result.append(Case(name, commands(study, products, origin, '', [*shape, 4]),
                                   HELD, 4, 'registered shuffle groups', observe=counts,
                                   services=('av_frame_clone','ff_filter_frame','vive_shuffle_accept','vive_shuffle_clear')))
    return result
