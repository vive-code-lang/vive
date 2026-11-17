from avfilter.super_equalizer.build import ROOTS, library
from . import Package

package = Package(feature="super-equalizer", patch="avfilter/super_equalizer/ffmpeg.patch",
                  caller="libavfilter/af_superequalizer", roots=ROOTS, library=library,
                  native_options=("--enable-filter=superequalizer",))
