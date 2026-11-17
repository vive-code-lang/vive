"""Register AAC/ADTS and LATM parsing and the shared MPEG-4 AudioSpecificConfig reader."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

AAC = Path(__file__).resolve().parents[2] / "aac"
ADTS = ("aacp_plan", "aacp_wait", "aacp_info")
LOAS = ("loas_plan",)
ASC = ("m4a_config",)


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    modules = (("parser", "parser", ADTS, "vive_aacparser.h", "aacparser_vive.h"),
               ("latm/read", "read", LOAS, "vive_loas.h", "loas_parser_vive.h"),
               ("config", "config", ASC, "vive_m4a.h", "m4a_vive.h"))
    groups = []
    for directory, stem, roots, interface, adapter in modules:
        for name in (interface, adapter):
            copyfile(AAC / directory / name, out / name)
        groups.append((AAC / directory / (stem + ".vive"), roots, ()))
    header = out / "vive_aac_parsers.h"
    header.write_text("".join(f'#include "{interface}"\n' for _, _, _, interface, _ in modules))
    return archive_exports(out, native, runtime, cc, header.name, "libvive_aac_parser.a", groups)


package = Package("aac-parser", "aac/parser/ffmpeg.patch", "libavcodec/aac_parser", ADTS, library,
                  ("--enable-parser=aac,aac_latm", "--enable-decoder=aac,aac_fixed,aac_latm"),
                  additional_callers=(("libavcodec/latm_parser", LOAS), ("libavcodec/mpeg4audio", ASC)))
