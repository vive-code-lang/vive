from swscale.color_lut.build import APPLY, CMS_ROUTE, GENERATION, LIGHT, LUT_ROUTE, TONE, library
from . import Package

package = Package(feature="swscale-color-lut", patch="swscale/color_lut/ffmpeg.patch",
                  caller="libswscale/lut3d", roots=APPLY + LUT_ROUTE, library=library,
                  additional_callers=(("libswscale/cms", TONE + GENERATION + LIGHT + CMS_ROUTE),),
                  native_options=("--enable-filter=scale",))
