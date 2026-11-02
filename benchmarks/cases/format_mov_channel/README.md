# MOV channel atom selection

The fast case runs the checked writer selection with FFmpeg 8.1.1's 578-word MOV channel registry and 12-word PCM preference table. The original quad, reversed-stereo and front-left inputs produce a named atom, explicit ordered labels and a bitmap. The registered seven-profile timer also opens streams, writes atoms, and handles real ALAC and QDM2 media. [Retained writer](../format_shared/archive/mov_chan_select.vive) · [FFmpeg registry fixture](qt_tables.hpp)
