"""Build the ProRes alpha bitstream decoder and signed-pitch plane writer."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ('prores_alpha_unpack', 'prores_alpha_store', 'prores_alpha_needed', 'prores_alpha_rows', 'prores_alpha_relation')

def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ('prores_alpha.h', 'prores_alpha_frame.h'):
        copyfile(HERE / name, out / name)
    for name in ('vive_filter_planes.h', 'vive_filter_view.h'):
        copyfile(HERE.parents[1] / 'avfilter/planes' / name, out / name)
    std = runtime.parent / 'std'
    source = HERE / 'alpha.vive'
    return archive_exports(out, compiler, runtime, cc, 'prores_alpha.h', 'libvive_prores_alpha.a',
                           [(source, ROOTS[:3], ()), (std / 'strided_range.vive', ROOTS[3:4], ()),
                            (std / 'strided_disjoint.vive', ROOTS[4:], ())],
                           procedures={'prores_alpha_rows': 'byte_rows_within', 'prores_alpha_relation': 'byte_rows_relation'},
                           flags=('-O3',), inline_private=(source,))
