# Ogg Vorbis packet duration

The original `rc2-test2_small.ogg` fixture has 256/2,048-sample blocks, two modes and a long second mode. This case replays the first 64 audio packet prefix bytes and previous-block states from the physical file. Each duration and updated block size is checked. The historical 1,075-packet public drain includes Ogg lacing, page granules, FFmpeg packets and callbacks. [Retained frame policy](../format_shared/archive/ogg_vorbis_frame.vive)
