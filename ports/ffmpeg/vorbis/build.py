"""Build the opt-in registered Vorbis encoder and decoder in FFmpeg 8.1.1."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from vorbis.dec_floor import build as dec_floor
from vorbis.dec_packet import build as dec_packet
from vorbis.dec_residue import build as dec_residue
from vorbis.dec_setup import build as dec_setup
from vorbis.enc_packet import build as enc_packet
from vorbis.enc_setup import build as enc_setup

HERE = Path(__file__).resolve().parent
COMPONENTS = (dec_setup, dec_floor, dec_residue, dec_packet, enc_setup, enc_packet)
COMMON = ("vorbis_nth_root", "vorbis_codewords", "vorbis_floor_neighbors", "vorbis_floor_render",
          "vorbis_floor_unpack", "vorbis_floor_pack")
SPECTRUM = ("vorbis_couple", "vorbis_floor_fit", "vorbis_normalize", "vorbis_nearest",
            "vorbis_residue_classes", "vorbis_collect", "vorbis_subtract", "vorbis_accumulate")
ENCODE = ("vorbis_write_codeword", "vorbis_floor_bits", "vorbis_residue_bits")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("common", "dsp", "encode"):
        copyfile(HERE / f"{name}_host.h", out / f"vorbis_{name}_host.h")
    copyfile(HERE / "vorbis_checked.h", out / "vorbis_checked.h")
    groups = [(HERE / "common.vive", COMMON, ()),
              (HERE / "spectrum.vive", SPECTRUM, (HERE / "math.vive",)),
              (HERE / "encode.vive", ENCODE, (HERE / "encode.vive",))]
    abi = ['#include "vorbis_checked.h"']
    for component in COMPONENTS:
        groups.extend(component.GROUPS)
        for header in component.HEADERS:
            copyfile(header, out / header.name)
            if header.name.endswith("_abi.h"):
                abi.append(f'#include "{header.name}"')
    (out / "vorbis_exports.h").write_text("\n".join(abi) + "\n")
    return archive_exports(out, native, runtime, cc, "vorbis_exports.h", "libvive_vorbis.a", groups)
