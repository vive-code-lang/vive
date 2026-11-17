"""Build the registered PlayStation audio container demuxers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FORMATS = ("ads", "svag", "svs", "vag", "vpk", "xvag")
PACKETS = {"ads": "ads_packet", "svs": "svs_packet", "vpk": "vpk_packet"}


def roots(name):
    callbacks = (name + "_probe", name + "_header", PACKETS.get(name, "psx_block_packet"))
    return (*callbacks, "vpk_seek") if name == "vpk" else callbacks


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_psx.h", out / "vive_psx.h")
    probes = tuple(name + "_probe" for name in FORMATS)
    demux = tuple(dict.fromkeys(root for name in FORMATS for root in roots(name)[1:]))
    source = HERE / "demux.vive"
    return archive_exports(out, native, runtime, cc, "vive_psx.h", "libvive_psx_demux.a",
                           [(HERE / "probe.vive", probes, ()), (source, demux, (source,))])
