# VP8 decoder storage

The codec reads compressed bytes and reconstructs pixels in checked Vive. The host allocates transient planes and separates complete container packets. FFmpeg 8.1.1, libwebp 1.6.0 and the public VP8 specification supply independent implementation and format references. [VP8 format](https://www.rfc-editor.org/rfc/rfc6386.html) · [Pinned FFmpeg decoder](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/vp8.c)

The frame header buffer holds segmentation/map/absolute flags at bytes 0–2, filter type/level/sharpness/deltas at 3–6, skip flag/probability at 7–8, partition count at 9, and entropy refresh at 10. Segment quantizers and filter deltas use four signed 16-bit slots each at 16 and 24. Map probabilities begin at 32. Eight reference/mode deltas begin at 36. Six dequantizers per segment start at 64. The 1,056 coefficient probabilities start at 128 in type, band, context, node order.

Each macroblock has a 32-byte mode record. Bytes 0–3 hold the segment, coefficient-skip flag, luma mode and chroma mode. Bytes 4–19 hold sixteen 4×4 luma prediction modes. Byte 20 records whether the block needs inner-edge loop filtering. The three padded work planes store full 16×16 luma and 8×8 chroma macroblocks. Final publication crops them to the coded width and height.

Maintainers changing these offsets should update the checked producers and consumers together: `control.vive` handles frame control, `coeff.vive` handles coefficient decoding, and `codec.c` allocates the buffers used by the standalone tool. Re-run the keyframe comparison before relying on a changed layout.
