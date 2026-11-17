"""Build FFmpeg's IPFS and IPNS gateway URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_gateway_plan', 'url_gateway_render')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    source = HERE / 'gateway.vive'
    return archive_exports(out, native, runtime, cc, 'vive_url_gateway.h', 'libvive_url_gateway.a',
                           [(source, ROOTS, (source,))])
