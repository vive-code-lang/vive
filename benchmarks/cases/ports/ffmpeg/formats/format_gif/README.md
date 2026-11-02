# GIF AVIO sub-block windows

The demuxer asks this procedure how much of an AVIO window it may consume. The cases include the actual one-byte refill fallback, a split payload, terminated windows and a 4 KiB window of maximum-length GIF sub-blocks. The check compares used bytes, pending payload length and the terminator flag. AVIO refill, seeking and packet ownership are outside the timer. [Caller](../../../../../../ports/ffmpeg/gif_demux/gif_demux_avio.h) · [Source change](https://github.com/vive-code-lang/vive/commit/1505726d3)
