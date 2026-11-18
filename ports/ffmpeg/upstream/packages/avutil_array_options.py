from avutil.option_arrays.build import ROOTS, library
from . import Package


package = Package("opt-arrays", "avutil/option_arrays/ffmpeg.patch", "libavutil/opt",
                  ROOTS, library, native_patches=("../option_string/binary-array-layout.patch",),
                  configured_roots=(("CONFIG_LIBVIVE_OPTION_STRING", "ff_arr_pod"),))
