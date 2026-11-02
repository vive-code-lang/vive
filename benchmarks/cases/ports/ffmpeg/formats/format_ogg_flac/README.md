# Chained Ogg FLAC packets

The original file contains two FLAC streams, each with two audio packets. After its first two headers, `chained-meta.ogg` has 1,255- and 1,163-byte audio packets, a 51-byte mapping, a 77-byte comment and the next two audio packets. This case retains the packet lengths and every prefix byte the checked policy can inspect. The registered comparison times FFmpeg packet drains over this four-output-packet chain and a separate 237-packet input. It also parses Ogg pages and publishes metadata. [Retained callback policy](../format_shared/archive/ogg_flac_packet.vive)
