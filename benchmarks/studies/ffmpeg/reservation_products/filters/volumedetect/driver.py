"""Replay the original histogram source comparisons, confirmation and marked graph."""
from reservation_products.filters import common
from reservation_products.filters.build import build

SCREEN = ('stock', 'prior', 'signed', 'index', 'last', 'signed-index', 'signed-last')
PACKED = ('stock', 'prior', 'signed-index', 'selected', 'pair-mask')
CONFIRM = ('stock', 'prior', 'selected')
COUNTERS = ('stock', 'prior', 'signed-index', 'selected')


def jobs(study, products, work):
    result = []
    for origin in common.ORIGINS:
        for n in (64, 2048):
            for fmt, channels, signal in [('s16', 2, 0), ('s16p', 2, 0), ('s16', 10, 1), ('s16p', 10, 1)]:
                shape = (n, fmt, channels, signal)
                stem = f'{fmt}-{channels}-{signal}-{n}'
                for group, roles in [('screen', SCREEN), ('packed', PACKED), ('confirm', CONFIRM)]:
                    name = f'{origin}-{group}-{stem}'
                    if common.requested(products, name):
                        result.append(common.audio_job(study, products, origin, name, shape, {r:r for r in roles}))
                name = f'{origin}-ir-{stem}'
                if (fmt, channels, n) in {('s16', 2, 64), ('s16', 2, 2048), ('s16p', 10, 2048)} and common.requested(products, name):
                    result.append(common.instruction_job(study, products, origin, name, shape,
                                                         {r:r for r in COUNTERS}, 'volumedetect'))
    return result
