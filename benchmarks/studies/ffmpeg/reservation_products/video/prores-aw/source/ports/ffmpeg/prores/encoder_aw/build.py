"""Build the classic ProRes encoder packet owner, coefficient writers and checked input gather."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('aw_configure', 'aw_frame_header', 'aw_slice_header', 'aw_picture_header', 'aw_store_size',
         'aw_gather', 'aw_coefficients', 'aw_alpha')

def library(out, native, cc, runtime):
    inc = out / 'include'
    inc.mkdir(parents=True, exist_ok=True)
    header = 'prores_aw_vive.h'
    copyfile(HERE / header, inc / header)
    adapter = inc / 'prores_aw_encoder.h'
    copyfile(HERE / 'adapter.h', adapter)
    for name in ('vive_filter_view.h', 'vive_filter_planes.h'):
        copyfile(HERE.parents[1] / 'avfilter/planes' / name, inc / name)
    copyfile(HERE.parents[1] / 'avutil/overlap_view.h', inc / 'overlap_view.h')
    std = HERE.parents[3] / 'core/std'
    groups = [(std / 'strided_range.vive', ('byte_rows_within',), ()),
              (std / 'strided_copy.vive', ('byte_rows_readable', 'byte_blit_rows'), ()),
              (HERE / 'blocks.vive', ('aw_transform',), True), (HERE / 'encoder.vive', ('aw_encode_frame',), True)]
    embed_exports(adapter, native, runtime, 'VIVE_AW_BODY', header, groups,
                  inline_private=(HERE / 'blocks.vive', HERE / 'encoder.vive'))
    exports = [(HERE / 'wire.vive', ROOTS[:5], ()), (HERE / 'gather.vive', ('aw_gather',), ()),
               (HERE / 'coefficients.vive', ('aw_coefficients', 'aw_alpha'), ())]
    return archive_exports(out, native, runtime, cc, 'include/' + header, 'libvive_prores_aw.a', exports,
                           inline_private=tuple(s for s, _, _ in exports))
