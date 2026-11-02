"""Compile the checked QOA wire format, packet and audio-frame owners, and LMS decoder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DEMUX = ('qoa_probe', 'qoa_read_stream', 'qoa_read_packet')
DECODE = ('qoa_decode_frame', 'qoa_samples')

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ('vive_qoa.h', 'qoa_input.h', 'qoa_decoder.h'):
        copyfile(HERE / name, out / name)
    frame, demux, decode, samples = (HERE / (s + '.vive') for s in ('frame', 'demux', 'decode', 'samples'))
    return archive_exports(out, native, runtime, cc, 'vive_qoa.h', 'libvive_qoa.a',
                           [(frame, DEMUX[:1], ()), (demux, DEMUX[1:], (demux,)),
                            (decode, DECODE[:1], (decode,)), (samples, DECODE[1:], ())],
                           flags=('-O3',), inline_private=(frame, demux, decode, samples))
