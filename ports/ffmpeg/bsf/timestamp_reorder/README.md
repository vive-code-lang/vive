# DTS to PTS reordering

The registered `dts2pts` bitstream filter reconstructs presentation timestamps for H.264 and HEVC packets. The checked receive callback fills the packet FIFO in decode order, indexes input timestamps by picture order count (POC) and GOP, and assigns the corresponding timestamp when a packet leaves the FIFO. At EOF it can derive a missing timestamp from the preceding picture's duration. [Filter](filter.vive) · [Queue and timestamp lookup](order.vive)

The H.264 path handles the three POC modes, top and bottom fields, frame-number wrap, IDR and MMCO 5 resets, observed field spacing and repeated slices in one packet. HEVC tracks temporal-layer-zero references, IDR/BLA pictures, VPS reorder limits and the first slice segment in each picture. FFmpeg supplies decoded CBS syntax, AVTree and FIFO storage, packet references, allocation and logging. [H.264](h264.vive) · [HEVC](hevc.vive) · [Native services](dts2pts_adapter.h) · [CBS field access](dts2pts_cbs.h)

Build the two AVCodec/AVUtil configurations against the FFmpeg 8.1.1 codeload archive at commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Run from this directory with the repository's built `core/.lake/build/bin/nativeC`.

```sh
python3 build.py --archive "$FFMPEG_ARCHIVE" --out "$WORK" --mode stock
python3 build.py --archive "$FFMPEG_ARCHIVE" --out "$WORK" --mode vive
python3 check.py --stock "$WORK/stock" --vive "$WORK/vive" --work "$WORK/compare"
```

The public client calls `av_bsf_get_by_name`, sends packets, receives until EAGAIN or EOF, and flushes the filter with queued input. Both configurations must reproduce the same payloads, packet metadata, return codes and debug messages. It also checks packet side data, individual buffer releases and presentation timestamps supplied by the independent encoders. Cases include missing timestamps, variable and zero durations, repeated GOPs past FIFO capacity, valid/invalid extradata, malformed and slice-free access units, mid-GOP startup and two pictures in one packet. [Public client](client.c) · [Comparison](check.py)

The small committed packet lists were encoded from synthetic YUV420 frames with x264 and x265. Each contains twelve pictures with B-frame reordering and the encoder's PTS and DTS for each input packet. The x264 stream uses two slices per picture. PyAV is needed only to regenerate these lists. Additional H.264 syntax fixtures exercise type-1 cycles, MMCO 5, complementary fields and type-2 POC using I_PCM slices. [Encoder recipe](make_fixtures.py) · [H.264 syntax fixtures](avc_fields.py)
