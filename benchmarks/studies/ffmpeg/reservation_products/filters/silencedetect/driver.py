"""Replay the original silence transition, private inlining and instruction cohorts."""
from reservation_products.filters import common
from reservation_products.filters.build import build

ROLES = {role: role for role in ('stock', 'prior', 'adjacent', 'increment', 'selected')}
INLINE = {role: role for role in ('prior', 'prior-inline', 'selected', 'selected-inline')}
FORMATS = [('s16', 2, 0), ('s16p', 10, 1), ('flt', 2, 0), ('fltp', 10, 1)]


def jobs(study, products, work):
    result = []
    for origin in common.ORIGINS:
        for n in (64, 2048):
            for fmt, channels, mono in FORMATS:
                shape = (n, fmt, channels, mono)
                stem = f'{fmt}-{channels}-{mono}-{n}'
                name = f'{origin}-{stem}'
                if common.requested(products, name):
                    result.append(common.audio_job(study, products, origin, name, shape, ROLES, proof=True))
                name = f'{origin}-private-inline-{stem}'
                if n == 2048 and channels == 10 and common.requested(products, name):
                    result.append(common.audio_job(study, products, origin, name, shape, INLINE, proof=True))
                name = f'{origin}-ir-{stem}'
                if (fmt, n) in {('s16', 64), ('s16p', 2048), ('fltp', 2048)} and common.requested(products, name):
                    result.append(common.instruction_job(study, products, origin, name, shape, ROLES, 'silencedetect'))
    return result
