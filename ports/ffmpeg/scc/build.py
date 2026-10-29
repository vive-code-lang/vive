"""Build the registered Scenarist input and output policies with their FFmpeg ABI."""
from pathlib import Path
import shutil
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FORMAT = ('scc_probe', 'scc_time', 'scc_words')
INPUT = ('scc_probe_reader', 'scc_read_header')
OUTPUT = ('scc_writer_begin', 'scc_writer_packet')
CALLERS = {'libavformat/sccdec': FORMAT + INPUT, 'libavformat/sccenc': OUTPUT}
OPTIONS = ('--enable-demuxer=scc', '--enable-muxer=scc')


def library(out, native, cc, runtime, flags=(), source=HERE):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('vive_scc.h', 'scc_input.h', 'scc_output.h'):
        shutil.copyfile(source / header, out / header)
    reader, writer = source / 'reader.vive', source / 'writer.vive'
    groups = ((source / 'input.vive', FORMAT, ()), (reader, INPUT, (reader,)),
              (writer, OUTPUT, (writer,)))
    return archive_exports(out, native, runtime, cc, 'vive_scc.h', 'libvive_scc.a', groups, flags)
