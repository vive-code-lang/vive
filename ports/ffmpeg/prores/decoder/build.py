"""Build the classic ProRes decoder for FFmpeg's registered AVCodec."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MATRICES = ("prores_permute", "prores_read_quant")
ROOTS = ("prores_decode_profile", *MATRICES, "prores_render_slice", "prores_decode_frame")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "prores_decoder_vive.h"
    for name in (header, "planes.h", "prores_decoder_frame.h", "prores_decoder_slice.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "decoder.vive"
    planes = HERE / "planes.vive"
    grants = (HERE / "frame.vive", HERE / "picture.vive", driver)
    groups = ((HERE.parent / "profile.vive", ("prores_decode_profile",), ()),
              (HERE / "fields.vive", MATRICES, ()),
              (planes, ("prores_render_slice",), (planes,)),
              (driver, ("prores_decode_frame",), grants))
    return archive_exports(out, compiler, runtime, cc, header, "libvive_prores_decoder.a",
                           groups, flags=("-O3",), value_roots=("prores_decode_profile",))
