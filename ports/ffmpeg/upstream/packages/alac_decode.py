"""Register the Surface decoder for Apple Lossless packets in libavcodec."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "alac/decoder"
MODULES = {
    "frames": ("alac_init", "alac_receive", "alac_close"),
    "cookie": ("alac_cookie", "alac_element", "alac_prefix", "alac_describe"),
    "samples": ("alac_unpack", "alac_channel", "alac_post", "alac_scale"),
}
ROOTS = tuple(root for roots in MODULES.values() for root in roots)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("alac_exports.h", "alac_registered.h"):
        copyfile(HERE / header, out / header)
    groups = []
    for name, roots in MODULES.items():
        source = HERE / (name + ".vive")
        groups.append((source, roots, (source,) if name == "frames" else ()))
    return archive_exports(out, native, runtime, cc, "alac_exports.h", "libvive_alac_decode.a", groups)


package = Package("alac-decode", "alac/decoder/registered.patch", "libavcodec/alac", ROOTS,
                  library, ("--enable-decoder=alac,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-encoder=alac,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-muxer=mov,caf,matroska,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-demuxer=mov,caf,matroska,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-filter=aresample,aformat"))
