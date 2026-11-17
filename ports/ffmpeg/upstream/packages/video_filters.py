"""FFmpeg's registered software video filters, grouped by their owning source file."""
from avfilter.video_build import VideoFilter
from . import Package


filters = (
    VideoFilter(
        'aspect', 'aspect', 'vf_aspect', 'setsar,setdar', 'vive_aspect.h', 'aspect_adapter.h',
        {
            'aspect': ('aspect_plan', 'aspect_expr'),
        }, foreign=('../../avutil/rational/float', '../../../../core/std/native/float_to_int'),
        assembly=('../../../../core/std/native/float_to_int',),
    ),
    VideoFilter(
        'copy', 'video-copy', 'vf_copy', 'copy', 'vive_video_copy.h', 'copy_adapter.h',
        {
            'view': ('video_copy_span',),
            'copy': ('video_copy_query', 'video_copy_frame'),
        }, foreign=('copy',),
        configure_probe='video_copy_span',
    ),
    VideoFilter(
        'extractplanes', 'extractplanes', 'vf_extractplanes', 'extractplanes,alphaextract', 'vive_extractplanes.h', 'extractplanes_adapter.h',
        {
            'control': ('extract_dimensions',),
            'formats': ('extract_query', 'extract_init', 'extract_input'),
            'frame': ('extract_activate',),
            'rows': ('extract_planar', 'extract_packed'),
        }, foreign=('formats', 'frame'), row_bounds='extract_rows_within',
    ),
    VideoFilter(
        'field', 'fieldselect', 'vf_field', 'field', 'vive_fieldselect.h', 'fieldselect_adapter.h',
        {
            'select': ('fieldselect_config', 'fieldselect_frame'),
        }, foreign=('select',), row_bounds='fieldselect_rows_within',
    ),
    VideoFilter(
        'hflip', 'hflip', 'vf_hflip', 'hflip', 'vive_hflip.h', 'hflip_adapter.h',
        {
            'config': ('hflip_query', 'hflip_config'),
            'frame': ('hflip_frame',),
            'rows': ('hflip_partition', 'hflip_slice', 'hflip_palette'),
        }, foreign=('config', 'frame'), row_bounds='hflip_rows_within', fixes=('native_edges.patch',),
    ),
    VideoFilter(
        'il', 'il', 'vf_il', 'il', 'vive_il.h', 'il_adapter.h',
        {
            'filter': ('il_reject_formats', 'il_chroma_height', 'il_frame'),
            'rows': ('il_clear_bytes', 'il_copy_bytes'),
        }, foreign=('filter', 'rows'), row_bounds='il_rows_within',
    ),
    VideoFilter(
        'interleave', 'interleave', 'f_interleave', 'interleave,ainterleave', 'vive_interleave.h', 'interleave_adapter.h',
        {
            'activate': ('interleave_before', 'interleave_activate',),
            'setup': ('interleave_init', 'interleave_config'),
        }, foreign=('activate', 'setup'), fixes=('native-corrections.patch',),
        configure_probe='interleave_before',
    ),
    VideoFilter(
        'mergeplanes', 'mergeplanes', 'vf_mergeplanes', 'mergeplanes', 'vive_mergeplanes.h', 'mergeplanes_adapter.h',
        {
            'plan': ('merge_mapping',),
            'config': ('merge_config',),
            'formats': ('merge_init', 'merge_formats'),
            'frame': ('merge_row', 'merge_frame'),
        }, foreign=('config', 'formats', 'frame'), row_bounds='merge_rows_within',
        configure_probe='merge_mapping',
    ),
    VideoFilter(
        'separatefields', 'separatefields', 'vf_separatefields', 'separatefields', 'vive_separate.h', 'field_adapter.h',
        {
            'fields': ('separate_config', 'separate_activate', 'separate_uninit'),
        }, foreign=('fields',), row_bounds='separate_rows_within', fixes=('native_custody.patch',),
    ),
    VideoFilter(
        'shuffleplanes', 'shuffleplanes', 'vf_shuffleplanes', 'shuffleplanes', 'vive_shuffleplanes.h', 'shuffleplanes_adapter.h',
        {
            'shuffle': ('shuffle_query', 'shuffle_config', 'shuffle_frame'),
        }, foreign=('shuffle',), row_bounds='shuffle_rows_within',
    ),
    VideoFilter(
        'split', 'split', 'split', 'split,asplit', 'vive_split.h', 'split_adapter.h',
        {
            'split': ('split_eof', 'split_init', 'split_activate'),
        }, foreign=('split',),
        configure_probe='split_eof',
    ),
    VideoFilter(
        'swapuv', 'swapuv', 'vf_swapuv', 'swapuv', 'vive_swapuv.h', 'swapuv_adapter.h',
        {
            'format': ('swapuv_format',),
            'swapuv': ('swapuv_query', 'swapuv_buffer', 'swapuv_frame'),
        }, foreign=('swapuv',),
        configure_probe='swapuv_format',
    ),
    VideoFilter(
        'weave', 'weave', 'vf_weave', 'weave,doubleweave', 'vive_weave.h', 'weave_adapter.h',
        {
            'weave': ('weave_query', 'weave_config', 'weave_frame', 'weave_uninit', 'weave_slice', 'weave_copy'),
        }, foreign=('weave',), row_bounds='weave_rows_within',
    ),
    VideoFilter(
        'crop', 'crop', 'vf_crop', 'crop', 'vive_crop.h', 'crop_adapter.h',
        {
            'command': ('crop_command', 'crop_link', 'crop_query'),
            'config': ('crop_clear', 'crop_config'),
            'frame': ('crop_frame',),
            'geometry': ('crop_pointer', 'crop_margins'),
        }, foreign=('command', 'config', 'frame', 'value'), row_bounds='crop_rows_within',
    ),
    VideoFilter(
        'fieldorder', 'fieldorder', 'vf_fieldorder', 'fieldorder', 'vive_fieldorder.h', 'fieldorder_adapter.h',
        {
            'frame': ('fieldorder_frame',),
            'plane': ('fieldorder_format', 'fieldorder_move', 'fieldorder_copy'),
        }, foreign=('frame',), row_bounds='fieldorder_rows_within',
    ),
    VideoFilter(
        'setparams', 'setparams', 'vf_setparams', 'setparams,setfield,setrange', 'vive_setparams.h', 'setparams_adapter.h',
        {
            'setparams': ('setparams_init', 'setparams_query', 'setparams_frame'),
        },
    ),
    VideoFilter(
        'vflip', 'vflip', 'vf_vflip', 'vflip', 'vive_vflip.h', 'vflip_adapter.h',
        {
            'frame': ('vflip_buffer', 'vflip_frame'),
            'plane': ('vflip_kind', 'vflip_view', 'vflip_bayer'),
        }, foreign=('frame',), row_bounds='vflip_rows_within',
    ),
)

packages = tuple(Package(
    feature=f.feature, patch=f"avfilter/{f.directory}/ffmpeg.patch",
    caller=f"libavfilter/{f.caller}", roots=f.roots, library=f.library,
    native_options=("--enable-filter=" + f.registrations,), native_patches=f.fixes,
) for f in filters)
