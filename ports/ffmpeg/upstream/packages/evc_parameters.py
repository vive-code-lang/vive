from h26x.evc_parameters.build import FLAGS, ROOTS, library
from . import Package

package = Package("evc-parameters", "h26x/evc_parameters/ffmpeg.patch", "libavcodec/evc_ps", ROOTS, library, FLAGS)
