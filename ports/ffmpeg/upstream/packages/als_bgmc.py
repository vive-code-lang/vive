"""MPEG-4 ALS block Gilbert–Moore arithmetic decoder and model caches."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "als/bgmc"
DECODE = ("als_bgmc_start", "als_bgmc_end", "als_bgmc_decode")
STORAGE = ("als_bgmc_open", "als_bgmc_close")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "bgmc_exports.h", out / "bgmc_exports.h")
    copyfile(HERE / "host.h", out / "als_bgmc_host.h")
    storage = HERE / "storage.vive"
    return archive_exports(out, native, runtime, cc, "bgmc_exports.h", "libvive_als_bgmc.a",
                           [(HERE / "decode.vive", DECODE, ()), (storage, STORAGE, (storage,))])


package = Package("als-bgmc", "als/bgmc/ffmpeg.patch", "libavcodec/bgmc", (*DECODE, *STORAGE), library,
                  ("--enable-decoder=als,pcm_s16le,pcm_s24le", "--enable-demuxer=mov", "--enable-muxer=crc"))
