"""Build the ZeroMQ publish/subscribe URL procedures."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('url_zmq_scheme','url_zmq_open','url_zmq_io','url_zmq_close')


def library(out,native,cc,runtime):
    out.mkdir(parents=True,exist_ok=True)
    for header in HERE.glob('*.h'):
        copyfile(header,out/header.name)
    source=HERE/'transport.vive'
    return archive_exports(out,native,runtime,cc,'vive_url_zmq.h','libvive_url_zmq.a',[(source,ROOTS,(source,))])
