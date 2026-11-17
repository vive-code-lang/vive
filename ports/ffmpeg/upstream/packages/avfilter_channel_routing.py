from avfilter.channel_routing.build import FILTERS, ROOTS, library
from . import Package

package = Package(
    feature="channel-routing",
    patch="avfilter/channel_routing/ffmpeg.patch",
    caller="libavfilter/af_channelmap",
    roots=ROOTS["map"],
    additional_callers=(("libavfilter/af_channelsplit", ROOTS["split"]),
                        ("libavfilter/af_join", ROOTS["join"]),
                        ("libavfilter/af_amerge", ROOTS["merge"])),
    library=library,
    native_options=(FILTERS,),
)
