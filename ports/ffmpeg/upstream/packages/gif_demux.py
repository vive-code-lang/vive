from gif_demux.build import library
from . import Package

package = Package(feature='gif_demux', patch='gif_demux/ffmpeg.patch', caller='libavformat/gifdec',
                  roots=('gif_demux_probe', 'gif_demux_application_id', 'gif_demux_block_window', 'gif_demux_header', 'gif_demux_packet'), library=library,
                  native_options=('--enable-demuxer=gif', '--enable-parser=gif', '--enable-decoder=gif'))
