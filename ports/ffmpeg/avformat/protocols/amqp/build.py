"""Build FFmpeg's checked AMQP protocol adapter."""
from pathlib import Path
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('amqp_address', 'amqp_open', 'amqp_read', 'amqp_write', 'amqp_close')


def library(out, native, cc, runtime):
    source = HERE / 'amqp.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_amqp.h', 'libvive_url_amqp.a',
                           [(source, ROOTS, (source,))],
                           headers=HERE.glob('*.h'))
