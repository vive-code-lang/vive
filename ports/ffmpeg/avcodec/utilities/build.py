"""Build codec metadata lookups, bounded utility bytes and timecode SEI."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = {
    "bytes": ("cu_native_load", "cu_native_store", "cu_zero", "cu_padded", "cu_xiph", "cu_pair"),
    "metadata": ("cu_classification", "cu_capability", "cu_name", "cu_profile", "cu_hw_config", "cu_cpb", "cu_matrix"),
    "clock": ("cu_clock_bits", "cu_time_sei"),
}


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE/"vive_codec_utilities.h",link/"vive_codec_utilities.h")
    groups = [(HERE/f"{name}.vive", roots, (HERE/f"{name}.vive",)) for name, roots in ROOTS.items()]
    return archive_exports(link,compiler,runtime,cc,"vive_codec_utilities.h","libvive_codec_utilities.a",groups)
