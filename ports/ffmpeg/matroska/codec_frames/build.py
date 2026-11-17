"""Build registered Matroska WavPack, ProRes, WebVTT and RealAudio reconstruction."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "rebuild": ("mkv_codec_clear_buffer", "mkv_codec_wv_piece", "mkv_codec_wavpack",
                "mkv_codec_prores_bytes", "mkv_codec_prores"),
    "subtitle": ("mkv_codec_copy_field", "mkv_codec_webvtt"),
    "realaudio": ("mkv_codec_real",),
}
ROOTS = tuple(name for group in MODULES.values() for name in group)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_codec_frames.h", link / "mkv_codec_frames.h")
    groups = []
    for key, names in MODULES.items():
        source = HERE / (key + ".vive")
        groups.append((source, names, (source,)))
    return archive_exports(link, native, runtime, cc, "mkv_codec_frames.h", "libvive_mkv_codec_frames.a", groups)
