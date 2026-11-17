"""Public AVFrame source and sink operations shared by video and audio graphs."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package


SOURCE = Path(__file__).resolve().parents[2] / 'avfilter/buffers'
SEND = ('buffer_source_add', 'buffer_source_close')
PULL = ('buffer_sink_pull', 'buffer_sink_discard')
PARAMETERS = ('buffer_source_hardware_ref', 'buffer_source_side_data')


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ('buffers_api.h', 'buffer_source_io.h', 'buffer_sink_io.h', 'parameters_io.h'):
        shutil.copyfile(SOURCE / header, out / header)
    frames, parameters = SOURCE / 'buffers.vive', SOURCE / 'parameters.vive'
    return archive_exports(out, native, runtime, cc, 'buffers_api.h', 'libvive_buffers.a',
                           [(frames, (*SEND, *PULL), (frames,)), (parameters, PARAMETERS, (parameters,))])


package = Package(feature='buffers', patch='avfilter/buffers/ffmpeg.patch',
                  caller='libavfilter/buffersrc', roots=(*SEND, *PARAMETERS),
                  additional_callers=(('libavfilter/buffersink', PULL),), library=library,
                  native_options=('--enable-filter=buffer,abuffer,buffersink,abuffersink',))
