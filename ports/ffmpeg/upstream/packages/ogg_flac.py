"""Build the current and pre-1.0 Ogg FLAC stream callbacks in libavformat."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from ogg.codecs.registration import write_registration
from . import Package


HERE = Path(__file__).resolve().parents[2] / "ogg/flac_mapping"
CALLBACKS = tuple("ogg_flac_mapping_" + name for name in ("header", "packet", "legacy"))


def library(out, native, cc, runtime):
    write_registration(native, HERE.parent / "codecs/registration.vive", out, ("flac",))
    header = "vive_ogg_flac.h"
    for name in (header, "ogg_flac_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "mapping.vive"
    roots = ("ogg_flac_mapping_kind", *CALLBACKS)
    return archive_exports(out, native, runtime, cc, header, "libvive_ogg_flac.a",
                           [(source, roots, (source,))])


package = Package("ogg-flac", "ogg/flac_mapping/ffmpeg.patch", "libavformat/oggparseflac",
                  CALLBACKS, library, ("--enable-demuxer=ogg,flac", "--enable-muxer=ogg,flac",
                                       "--enable-decoder=flac", "--enable-encoder=flac",
                                       "--enable-parser=flac"))
