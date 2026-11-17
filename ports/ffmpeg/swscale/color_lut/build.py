"""Build the checked FFmpeg color management workers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
APPLY = ("sws_lut_apply",)
LUT_ROUTE = ("sws_lut_route",)
CMS_ROUTE = ("sws_cms_match",)
LIGHT = ("sws_cms_luminance",)
TONE = ("sws_cms_curve", "sws_cms_tone_table")
GENERATION = ("sws_cms_jobs", "sws_cms_partition", "sws_cms_slice")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_color_lut.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "plane_span.h")
    tone = HERE / "tone.vive"
    gamut = HERE / "gamut.vive"
    generate = HERE / "generate.vive"
    route = HERE / "route.vive"
    groups = [(HERE / "apply.vive", APPLY, ()), (tone, TONE, (tone,)),
              (generate, GENERATION, (generate, gamut, tone)), (gamut, LIGHT, (gamut,)),
              (route, LUT_ROUTE + CMS_ROUTE, ())]
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_color_lut.a", groups)
