"""IEC 61937 elementary stream framing and carrier delivery."""
from pathlib import Path

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
SWAP = ("spdif_swap", "spdif_swap_within")
INPUT = ("spdif_input_flags", "spdif_input_probe", "spdif_input_packet")
DTS = ("spdif_dts_header", "spdif_dts_payload")
MAT = ("spdif_mat_packet",)
OUTPUT = ("spdif_output_open", "spdif_output_packet", "spdif_output_close")
WIRE = ("spdif_wire_shape",)
SOURCES = {"input": INPUT, "output": OUTPUT, "wire": WIRE + SWAP, "dts": DTS, "mat": MAT}


def library(out, native, cc, runtime):
    groups = []
    for name,roots in SOURCES.items():
        module = HERE / (name + ".vive")
        grants = (module,HERE/"codecs.vive") if name == "output" else (module,)
        groups.append((module,roots,grants))
    return archive_exports(out,native,runtime,cc,"vive_spdif.h","libvive_spdif.a",groups,
                           headers=tuple(HERE.glob("*.h")),generated_header=True)
