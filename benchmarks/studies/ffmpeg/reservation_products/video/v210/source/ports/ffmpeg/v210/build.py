"""Build the checked v210 geometry and packed 4:2:2 row operations."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports, embed_exports

HERE = Path(__file__).resolve().parent


def library(out, native, cc, runtime):
    (out / 'include').mkdir(parents=True, exist_ok=True)
    header = 'include/vive_v210.h'
    copyfile(HERE / 'vive_v210.h', out / header)
    adapter = out / 'include/vive_v210_local.h'
    copyfile(HERE / 'vive_v210_local.h', adapter)
    rows = [(HERE / 'encode.vive', ('v210_pack_local',), ()),
            (HERE / 'decode.vive', ('v210_unpack_local',), ())]
    embed_exports(adapter, native, runtime, 'VIVE_V210_PIXEL_ROWS', 'vive_v210.h', rows,
                  procedures={'v210_pack_local': 'v210_pack', 'v210_unpack_local': 'v210_unpack'},
                  inline_private=(HERE / 'encode.vive', HERE / 'decode.vive'))
    return archive_exports(out, native, runtime, cc, header, 'libvive_v210.a', [
        (HERE / 'layout.vive', ('v210_packet_size', 'v210_min_packet', 'v210x_min_packet'), ()),
        (HERE / 'encode.vive', ('v210_pack',), ()),
        (HERE / 'decode.vive', ('v210_unpack',), ()),
    ], flags=('-O3',), inline_private=(HERE / 'encode.vive', HERE / 'decode.vive'))
