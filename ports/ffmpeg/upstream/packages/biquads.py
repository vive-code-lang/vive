from avfilter.biquads.build import ROOTS, library
from . import Package

package = Package(
    feature="biquads",
    patch="avfilter/biquads/ffmpeg.patch",
    caller="libavfilter/af_biquads",
    roots=tuple(root for roots in ROOTS.values() for root in roots),
    library=library,
    native_options=("--enable-filter=lowpass,highpass,bandpass,bandreject,allpass,equalizer,biquad,bass,lowshelf,tiltshelf,treble,highshelf",),
)
