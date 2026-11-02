"""Count the real FFmpeg index and stream-header services on three original films."""
from struct import unpack

from reservation_products.counter_build import build, native_jobs
from reservation_products.guest import Case, Region
from reservation_products.smacker.media import films

FIELDS = ('format=format_name:stream=index,codec_name,codec_tag_string,width,height,time_base,'
          'sample_aspect_ratio,duration_ts,sample_rate,channels')
SERVICES = ('av_add_index_entry', 'ff_vive_smacker_index_read', 'ff_vive_smacker_index_add',
            'vive_smacker_demux_index')


def guest_cases(study, products, work, requested=None):
    cases = []
    for name, media in films(products, ('wetlogo', 'stereo', 'example'),
                             products.requested_jobs if requested is None else requested):
        with media.open('rb') as source:
            source.seek(12)
            frames, _, flags = unpack('<III', source.read(12))
        commands = {arm: [study.exe(products, arm), '-v', 'error', '-i', media, '-show_entries',
                          FIELDS, '-of', 'json'] for arm in study.manifest['arms']}
        cases.append(Case(name+'-header', commands, Region.callback('smacker_read_header'),
                          frames+(flags & 1), 'index entry', services=SERVICES))
    return cases


def jobs(study, products, work):
    return native_jobs(guest_cases(study, products, work, products.requested_jobs or study.manifest['default_jobs']))
