# JPEG bitstream writer

MJPEG, AMV and predictive lossless JPEG share this writer. Surface chooses the marker layout, component sampling, quantization tables, Huffman selectors and metadata. It splits ICC profiles into APP2 segments and computes their allocation size, including overflow handling. The same signed-amplitude rule drives both ordinary DC coding and lossless prediction. [Headers and markers](header.vive) · [Tables, capacity and byte stuffing](tables.vive) · [Amplitude coding](../amplitude.vive)

The adapter projects each FFmpeg writer's buffer and pending bits into the shared [Surface bit cursor](../../avcodec/put_bits.vive). After writing, it restores the byte position, cached value and free-bit count so a different codec stage can resume in the same packet. FFmpeg supplies codec metadata, pixel-format descriptors, its identification string and the target's native-endian input tables.

Configure FFmpeg with `--enable-libvive-mjpeg-writer`. The focused comparison uses the pinned native writer as its oracle. It checks whole packet buffers and their padding, canonical Huffman assignments, signed amplitudes, ICC fragments, capacity overflow and both quantization-matrix layouts.

```sh
python3 ports/ffmpeg/mjpeg/writer/check.py \
  --stock "$build/stock" --link "$build/link" --work /tmp/jpeg-writer
```

The wire rules follow FFmpeg 8.1.1's `libavcodec/mjpegenc_common.c`, copyright Fabrice Bellard and Alex Beregszaszi. [Pinned source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavcodec/mjpegenc_common.c) · [LGPL 2.1 or later](../../upstream/licenses/COPYING.LGPLv2.1)
