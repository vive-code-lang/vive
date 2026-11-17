"""Build the registered MD5 and tee URL callbacks and shared tee options."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MD5 = ('url_md5_open', 'url_md5_write', 'url_md5_close')
TEE = ('url_tee_open', 'url_tee_process', 'url_tee_token')
OPTIONS = ('url_tee_options',)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header, out / header.name)
    digest, tee = HERE / 'md5.vive', HERE / 'tee.vive'
    return archive_exports(out, native, runtime, cc, 'vive_protocol_outputs.h', 'libvive_url_outputs.a',
                           [(digest, MD5, (digest,)), (tee, TEE + OPTIONS, (tee,))])
