from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "tak" / "decoder"
GROUPS = {
    "frames": ("tak_decoder_open", "tak_decoder_receive", "tak_decoder_close", "tak_update_info"),
    "predict": ("tak_channel",),
    "stereo": ("tak_stereo", "tak_pair", "tak_raw", "tak_finish_plane", "tak_narrow", "tak_wide"),
}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for filename in ("tak_decode_exports.h", "registered.h", "dsp.h"):
        name = filename if filename.endswith("exports.h") else "tak_decode_" + filename
        shutil.copyfile(HERE / filename, out / name)
    groups = []
    for mod, roots in GROUPS.items():
        source = HERE / (mod + ".vive")
        groups.append((source, roots, (source,) if mod == "frames" else ()))
    return archive_exports(out, native, runtime, cc, "tak_decode_exports.h", "libvive_tak_decode.a", groups)


package = Package(
    feature="tak-decode", patch="tak/decoder/registered.patch", caller="libavcodec/takdec",
    roots=("tak_decoder_open", "tak_decoder_close", "tak_decoder_receive", "tak_channel",
           "tak_pair", "tak_raw", "tak_finish_plane", "tak_narrow", "tak_wide"),
    additional_callers=(("libavcodec/takdsp", ("tak_stereo",)),),
    configured_roots=(("HAVE_THREADS", "tak_update_info"),),
    library=library,
    native_options=("--enable-decoder=tak,pcm_s16le,pcm_s24le,pcm_u8", "--enable-demuxer=tak",
                    "--enable-parser=tak", "--enable-encoder=pcm_s16le,pcm_s24le,pcm_u8",
                    "--enable-muxer=crc,framecrc,framemd5,pcm_s16le,pcm_s24le,pcm_u8", "--enable-filter=aresample"),
)
