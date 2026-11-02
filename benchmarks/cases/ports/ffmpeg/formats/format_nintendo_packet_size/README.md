# Nintendo DSP ADPCM packet size

The retained checked procedure comes from `0a98cf40f2996bb575aa7a774e352a10789e68e3:ports/ffmpeg/nintendo_packets/packet.vive`. The BRSTM, BCSTM and BFSTM recordings supply channel counts 6, 2 and 1. The independent Clang++ and Rust controls calculate payload, coefficient, history and total bytes for ordinary and final blocks, including the 49,376-byte BRSTM and 6,593-byte final BFSTM packet. Qualification also checks the signed FFmpeg packet-size limit and unchanged output words after refusal.

`ffmpeg-port-nintendo-packet-dispatch` separately counts the installed seek, packet-read and unref calls for all three recordings over file and resident AVIO. `stdlib-xatu-record-offsets` separately exercises the original BRSTM offset comparator. [Registered packet receiver](../../../../../studies/ffmpeg/reservation_products/formats/nintendo-packet-dispatch)
