"""Install the RK Audio decoder in the pinned libavcodec registry."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FRAME = ("rka_header", "rka_reset_channel", "rka_emit", "rka_packet")
ROOTS = ("rka_range_start", "rka_channel", *FRAME)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE/"rka_decoder.h", out/"rka_decoder.h")
    copyfile(HERE/"registered.h", out/"rka_decode_registered.h")
    controller = HERE / "frame.vive"
    return archive_exports(out, native, runtime, cc, "rka_decoder.h", "libvive_rka_decode.a",
                           ((HERE/"range.vive", ROOTS[:1], ()), (HERE/"filter.vive", ROOTS[1:2], ()),
                            (controller, FRAME, (controller,))))
