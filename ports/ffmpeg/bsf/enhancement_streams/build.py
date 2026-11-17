"""Build the registered Dolby Vision, LCEVC and Media 100 packet transforms."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
DOVI = ("enh_dovi_hevc", "enh_dovi_av1", "enh_dovi_config")
LCEVC = ("enh_lcevc_fragment",)
MEDIA100 = ("enh_media100",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_enhancement_streams.h", "dovi_adapter.h", "lcevc_adapter.h",
                 "media100_adapter.h"):
        copyfile(HERE / name, out / name)
    dovi, lcevc = (HERE / name for name in ("dovi.vive", "lcevc.vive"))
    return archive_exports(out, native, runtime, cc, "vive_enhancement_streams.h",
                           "libvive_enhancement_streams.a", [(dovi, DOVI, (dovi,)),
                           (lcevc, LCEVC, (lcevc,)), (HERE / "media100.vive", MEDIA100, ())])
