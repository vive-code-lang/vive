"""Build the multi-codec game-audio demuxer callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PACKETS = {"genh": "genh_packet", "msf": "msf_packet", "musx": "game_block_packet", "rsd": "rsd_packet"}


def roots(name):
    return name + "_probe", name + "_header", PACKETS[name]


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "psx/vive_psx.h", out / "vive_psx.h")
    copyfile(HERE / "vive_game_audio.h", out / "vive_game_audio.h")
    shared = ("genh", "msf", "musx")
    probes = tuple(name + "_probe" for name in shared)
    demux = tuple(root for name in shared for root in roots(name)[1:])
    source = HERE / "demux.vive"
    rsd = HERE / "rsd.vive"
    return archive_exports(out, native, runtime, cc, "vive_game_audio.h", "libvive_game_audio.a",
                           [(HERE / "probe.vive", probes, ()), (source, demux, (source,)), (rsd, roots("rsd"), (rsd,))])
