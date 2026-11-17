from avfilter.signal_sources.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="signal-sources",
    patch="avfilter/signal_sources/ffmpeg.patch",
    caller="libavfilter/asrc_sine",
    roots=("source_activate", *ROOTS["sine.vive"]),
    additional_callers=(("libavfilter/asrc_anoisesrc", ("source_activate", *ROOTS["noise.vive"])),
                        ("libavfilter/asrc_anullsrc", ("source_activate",)),
                        ("libavfilter/vive_signal_sources", ("source_duration", "source_formats"))),
    library=library,
    native_options=(FILTERS,),
)
