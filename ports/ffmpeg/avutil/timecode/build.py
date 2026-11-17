"""Build checked libavutil timecode conversion, formatting and initialization."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PUBLIC = ("tc_adjust", "tc_smpte", "tc_frame_smpte", "tc_print_mpeg", "tc_print_smpte",
          "tc_print_frame", "tc_rate", "tc_parse", "tc_component_start")
INTERNAL = ("tc_decode_smpte",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_timecode.h"
    for name in (header, "timecode_adapter.h", "smpte_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, header, "libvive_timecode.a",
                           [(HERE / "timecode.vive", PUBLIC + INTERNAL, ())])
