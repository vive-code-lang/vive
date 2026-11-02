"""Count registered audio decode work and verify complete PCM."""
from reservation_products.counter_build import build, native_jobs
from reservation_products.guest import Case, Region
from reservation_products.smacker.media import films

SERVICES = tuple('vive_smacker_'+name for name in ('audio8_apply', 'audio16_apply', 'audio_size',
                 'audio_header', 'audio_init', 'audio_tables', 'audio_uses_vlc', 'audio_seeds_fit',
                 'audio_codebooks'))


def guest_cases(study, products, work, requested=None):
    cases = []
    for name, media in films(products, ('wetlogo', 'stereo'),
                             products.requested_jobs if requested is None else requested):
        for scope, limit in [('first', ['-frames:a', '1']), ('full', [])]:
            commands = {arm: [study.exe(products, arm), '-v', 'error', '-threads', '1', '-i', media,
                              '-map', '0:a:0', '-threads', '1', '-c:a', 'pcm_s16le', *limit,
                              '-f', 's16le', '-'] for arm in study.manifest['arms']}
            cases.append(Case(f'{name}-{scope}', commands, Region.callback('smka_decode_frame'), 1,
                              'decoded audio history', services=SERVICES))
    return cases


def jobs(study, products, work):
    return native_jobs(guest_cases(study, products, work, products.requested_jobs or study.manifest['default_jobs']))
