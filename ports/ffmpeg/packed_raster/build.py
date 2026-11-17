"""Build the packed single-plane image codecs against FFmpeg's frame and packet API."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
AVUTIL = HERE.parent / 'avutil'
DECODERS = {
    'ptx': ('ptx_frame', 'ptx_decode_frame', 'raster_raw_rows', 'ff_get_buffer'),
    'aliaspixdec': ('alias_pix_frame', 'decode_frame', 'raster_alias_rows', 'ff_get_buffer'),
    'wbmpdec': ('wbmp_frame', 'wbmp_decode_frame', 'raster_raw_rows', 'ff_thread_get_buffer'),
}
ENCODERS = {
    'aliaspixenc': ('alias_pix_encode', 'encode_frame', 'alias_pix_write', True),
    'wbmpenc': ('wbmp_encode', 'wbmp_encode_frame', 'wbmp_write', False),
}
CALLERS = tuple((f'libavcodec/{unit}', (worker, 'raster_writable'))
                for unit, (_, _, worker, _) in DECODERS.items()) + tuple(
                (f'libavcodec/{unit}', (worker, 'raster_readable'))
                for unit, (_, _, worker, _) in ENCODERS.items())


def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'raster_vive.h'
    copyfile(HERE / header, inc / header)
    for role in ('decode', 'encode'):
        copyfile(HERE / (role + '.h'), inc / ('raster_' + role + '.h'))
        copyfile(AVUTIL / (role + 'r_planes.h'), inc / ('raster_' + role + 'r_planes.h'))
    for role, units in [('decode', DECODERS), ('encode', ENCODERS)]:
        for unit, (root, callback, worker, allocator) in units.items():
            adapter = inc / ('raster_' + unit + '.h')
            policy = (f'#define VIVE_RASTER_GET {allocator}\n' if role == 'decode' else
                      '#define VIVE_RASTER_INTERNAL_BUFFER\n' if allocator else '')
            adapter.write_text(f'#define VIVE_RASTER_ROOT vive_{root}\n#define VIVE_RASTER_CALLBACK {callback}\n'
                               f'#define VIVE_RASTER_WORKER vive_{worker}\n' + policy + f'#include "raster_{role}.h"\n')
            embed_exports(adapter, native, runtime, 'VIVE_RASTER_FRAME_BODY', header,
                          [(HERE / (role + '.vive'), (root,), True)])
    groups = [(HERE / 'rows.vive', ('raster_raw_rows','raster_alias_rows'), ()),
              (HERE / 'write.vive', ('alias_pix_write','wbmp_write'), ()),
              (AVUTIL/'decoder_planes.vive',('raster_writable',),()),
              (AVUTIL/'encoder_planes.vive',('raster_readable',),())]
    return archive_exports(out,native,runtime,cc,'include/'+header,'libvive_packed_raster.a',groups,
                           procedures={'raster_writable':'decoder_writable_plane','raster_readable':'encoder_readable_plane'})
