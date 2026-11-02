"""Link the checked FITS image and header code into the registered FFmpeg components."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports
from .registration import write_registration

HERE = Path(__file__).resolve().parent
ENCODE = ('fits_encode_plane', 'fits_zero_tail')
MUX = ('fits_write_header',)
CARD = ('fits_card', 'fits_card_step')
DECODE = ('fits_decode_row', 'fits_output_format')
DEMUX = ('fits_probe_bytes', 'fits_hdu_extent')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    write_registration(inc / 'fits_registry.h', native, HERE / 'registration.vive')
    header = 'fits_vive.h'
    copyfile(HERE / header, inc / header)
    for name in ('encode', 'mux', 'view', 'card', 'decode', 'demux', 'numeric'):
        copyfile(HERE / (name + '.h'), inc / ('fits_' + name + '.h'))
    for name in ('vive_filter_view.h', 'vive_filter_planes.h'):
        copyfile(HERE.parent / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parent / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    for name in ('ambient_f64.h', 'ieee.h'):
        copyfile(runtime / name, inc / name)
    std = HERE.parents[2] / 'core/std'
    adapter = inc / 'fits_encode.h'
    embed_exports(inc / 'fits_view.h', native, runtime, 'VIVE_FITS_VIEW_BODY', header,
                  [(std / 'strided_range.vive', ('byte_rows_within',), ()),
                   (std / 'strided_copy.vive', ('byte_rows_readable',), ()),
                   (std / 'strided_disjoint.vive', ('byte_rows_relation',), ())])
    owner = HERE / 'owner.vive'
    embed_exports(adapter, native, runtime, 'VIVE_FITS_OWNER_BODY', header,
                  [(owner, ('fits_encode_frame',), True)], inline_private=(owner,))
    for name, module, roots in (
            ('mux', 'mux', ('fits_mux_open', 'fits_mux_packet')),
            ('card', 'fields', ('fits_header_defaults', 'fits_apply_card'))):
        source = HERE / (module + '.vive')
        embed_exports(inc / ('fits_' + name + '.h'), native, runtime, 'VIVE_FITS_' + name.upper() + '_BODY',
                      header, [(source, roots, True)], inline_private=(source,))
    pixels = HERE / 'pixels.vive'
    floating = std / 'ambient_f64.vive'
    decode = HERE / 'decode.vive'
    demux = HERE / 'demux.vive'
    embed_exports(inc / 'fits_decode.h', native, runtime, 'VIVE_FITS_DECODE_BODY', header,
                  [(decode, ('fits_decode_frame',), (decode, pixels, floating))], inline_private=(decode,))
    embed_exports(inc / 'fits_demux.h', native, runtime, 'VIVE_FITS_DEMUX_BODY', header,
                  [(demux, ('fits_demux_open', 'fits_probe_score', 'fits_read_packet'), True)], inline_private=(demux,))
    groups = [(HERE / 'encode.vive', ENCODE, ()), (HERE / 'header.vive', MUX, ()),
              (HERE / 'card.vive', CARD, ()), (pixels, ('fits_decode_row',), (pixels, floating)),
              (HERE / 'formats.vive', ('fits_output_format',), ()), (demux, DEMUX, ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_fits.a', groups,
                           flags=('-O3', '-fno-math-errno', '-include', str(HERE / 'numeric.h')),
                           inline_private=tuple(src for src, _, _ in groups))
