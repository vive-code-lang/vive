"""Build the registered GIF demuxer with checked header and packet control."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = 'vive_gif_demux.h'
    for name in (header, 'gif_demux_avio.h'):
        copyfile(HERE / name, out / name)
    probe, scan, packet = (HERE / (name + '.vive') for name in ('probe', 'input', 'packet'))
    groups = [(probe, ('gif_demux_probe', 'gif_demux_application_id', 'gif_demux_block_window'), ()), (scan, ('gif_demux_header',), (scan,)),
              (packet, ('gif_demux_packet',), (packet,))]
    return archive_exports(out, native, runtime, cc, header, 'libvive_gif_demux.a', groups,
                           flags=('-O3',))
