"""Build the checked Kostya coefficient writer, rate estimator and alpha coder."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('ks_write_coefficients', 'ks_estimate_coefficients', 'ks_alpha_plane', 'ks_gather_tile', 'ks_quant_matrix',
         'ks_trellis', 'ks_trace_quants', 'ks_frame_header', 'ks_picture_header', 'ks_slice_header', 'ks_store_size')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'prores_ks_vive.h'
    copyfile(HERE / header, inc / header)
    adapter = inc / 'prores_ks_encoder.h'
    copyfile(HERE / 'adapter.h', adapter)
    for name in ('vive_filter_view.h', 'vive_filter_planes.h'):
        copyfile(HERE.parents[1] / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parents[1] / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[3] / 'core/std'
    groups = [(std / 'strided_range.vive', ('byte_rows_within',), ()),
              (std / 'strided_copy.vive', ('byte_rows_readable', 'byte_blit_rows'), ()),
              (HERE / 'blocks.vive', ('ks_transform',), True),
              (HERE / 'rate.vive', ('ks_rate_row',), True), (HERE / 'frame.vive', ('ks_encode_frame',), True)]
    embed_exports(adapter, native, runtime, 'VIVE_KS_BODY', header, groups,
                  inline_private=(HERE / 'blocks.vive', HERE / 'rate.vive', HERE / 'frame.vive'))
    exports = [(HERE / 'entropy.vive', ROOTS[:2], ()), (HERE / 'alpha.vive', ROOTS[2:3], ()),
               (HERE / 'pixels.vive', ROOTS[3:5], ()), (HERE / 'trellis.vive', ROOTS[5:7], ()),
               (HERE / 'wire.vive', ROOTS[7:], ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_prores_ks.a', exports,
                           inline_private=tuple(source for source, _, _ in exports))
