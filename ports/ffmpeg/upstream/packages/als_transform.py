from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "als" / "transform"
MLZ = ("als_mlz_open", "als_mlz_clear", "als_mlz_decode")
MCC = ("als_channel_data", "als_restore_channels")
FLOAT = ("als_float_frame", "als_float_plane", "als_plane_shape")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "als_transform_exports.h"
    for path, target in ((header, header), ("registered.h","als_transform_registered.h"), ("mlz_registered.h","als_mlz_registered.h")):
        copyfile(HERE / path, out / target)
    groups = []
    for module, roots in (("correlation",MCC),("float",(*FLOAT,"als_float_bits")),("mlz",MLZ)):
        source = HERE / (module + ".vive")
        groups.append((source, roots, (source,)))
    return archive_exports(out, native, runtime, cc, header,"libvive_als_transform.a",groups)


package = Package("als-transform","als/transform/ffmpeg.patch","libavcodec/alsdec",MCC+FLOAT,library,
                  ("--enable-decoder=als","--enable-demuxer=mov","--enable-encoder=pcm_s16le,pcm_s32le,pcm_f32le",
                   "--enable-muxer=crc,pcm_s16le,pcm_s32le,pcm_f32le","--enable-filter=aresample"),
                  additional_callers=(("libavcodec/mlz",MLZ),))
