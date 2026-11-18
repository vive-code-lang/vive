"""Register floating/fixed classic AAC startup and the common Huffman tables."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "aac/initialize"
HEADER = "vive_aac_initialize.h"
BOOKS = ("aac_boot_books", "aac_boot_common")
FLOAT = ("aac_float_open", "aac_float_tables")
FIXED = ("aac_fixed_open", "aac_fixed_tables")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / "windows.vive", ("aac_boot_kbd",), ())]
    for kind, roots in (("common", (*BOOKS, "aac_boot_float", "aac_boot_latm")), ("float", FLOAT), ("fixed", FIXED)):
        source = HERE / (kind + ".vive")
        grants = (source,) if kind == "common" else (source, HERE / "profile.vive")
        groups.append((source, roots, grants))
    return archive_exports(out, compiler, runtime, cc, HEADER, "libvive_aac_initialize.a", groups)


package = Package("aac-initialize", "aac/initialize/ffmpeg.patch", "libavcodec/aac/aacdec_tab", BOOKS,
                  library, ("--enable-decoder=aac,aac_fixed", "--enable-encoder=aac"),
                  additional_callers=(("libavcodec/aac/aacdec_float", FLOAT),
                                      ("libavcodec/aac/aacdec_fixed", FIXED), ("libavcodec/aactab", ())),
                  caller_conditions=(("libavcodec/aac/aacdec_float", "CONFIG_AAC_DECODER"),
                                     ("libavcodec/aac/aacdec_fixed", "CONFIG_AAC_FIXED_DECODER")),
                  caller_features=(("libavcodec/aac/aacdec", "CONFIG_AAC_LATM_DECODER", ("aac_boot_latm",)),
                                   ("libavcodec/aactab", "CONFIG_AAC_ENCODER", ("aac_boot_float",)),
                                   ("libavcodec/aactab", "CONFIG_AAC_DECODER", ("aac_boot_float",))))
