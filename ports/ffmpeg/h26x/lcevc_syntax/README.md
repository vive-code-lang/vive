# LCEVC coded-bitstream syntax

FFmpeg's LCEVC coded-bitstream registration reads and writes each NAL and its six defined process-block payloads through Surface. The same field grammar drives reading and writing, including inferred values, trace order, persistent configuration, metadata, extension bits and provisional writes used to determine the payload size. The outer fragment and block-list provider is in [lcevc_cbs](../lcevc_cbs/).

- [nal.vive](nal.vive) handles the NAL header, size fields, block boundaries, extensions and trailing bits.
- [config.vive](config.vive) handles sequence, global and picture parameters. [payload.vive](payload.vive) handles encoded data, SEI, VUI and filler.
- [fields.vive](fields.vive) and [io.vive](io.vive) connect the grammar to named native fields and CBS callbacks. [bitstream.vive](bitstream.vive) implements the multi-byte integer encoding.

Build FFmpeg with `--enable-libvive-lcevc-syntax` using the upstream media package. Run `python3 ports/ffmpeg/h26x/lcevc_syntax/check.py STOCK_BUILD VIVE_BUILD 8bit_2D.lcevc 8bit_2D_vui.lcevc` with the two upstream FATE streams. The differential exercises logical truncations, write capacity, exact observed fields, inferred-value refusals, public fragment read/write and registered metadata edits.
