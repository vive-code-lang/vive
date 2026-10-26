# H.264 inverse-transform benchmark data

The three elementary streams contain 48 frames each at 320×192. The deterministic source mixes directional ramps and XOR textures. The generator and encoder settings are in `../../h264_idct_bench.py`. Baseline and High exercise checked 8-bit transforms. High 10 is a decoder control whose registered coefficients and pixels stay on the stock path. Retaining the exact encoded bytes allows replay without an external encoder.

`residuals.bin.gz` contains the ordered capture from the Baseline run followed by the High run. Each 101-byte record has a one-byte callback kind (0 for full, 1 for DC), a four-byte little-endian signed stride, 16 predicted pixels in logical row order, 32 coefficient bytes, 16 result pixels and 32 resulting coefficient bytes. All observed strides are +320 bytes. Capture counts describe decoder calls during stream acquisition and decoding. They are not unique blocks per output frame.

`m5max.json` records the host, C compiler, fixture generation, FFmpeg pin, selected function names, observation window, raw per-arm times and derived summaries. Each `pairs` row is one case in one round. `ns` is the total timed nanoseconds for that arm's block or frame count. The per-arm summaries use the sample median. The paired summaries divide Vive time per item by the same round's control time per item, then compute the median and inclusive quartiles over rounds.

From the repository root, build the stock and opt-in profile, qualify the retained streams, then measure on a quiet Apple Silicon machine. The script verifies that the stock clients selected FFmpeg's NEON full and DC functions before admitting these controls.

```sh
python3 ports/ffmpeg/upstream/h264_idct_build.py
python3 ports/ffmpeg/h264_idct_bench.py qualify
python3 ports/ffmpeg/h264_idct_bench.py measure --json .research-cache/ffmpeg/h264-idct/replay.json
```

To generate new streams with the same inputs, pass `--encoder PATH` to `qualify`, using a build of FFmpeg with 8- and 10-bit libx264. The retained fixtures came from FFmpeg 7.1. The three-arm callback benchmark links its candidate through the real `H264DSPContext` adapter, including Core's view checks. It restores inputs outside the measured region, warms 8,192 calls and times batches of 128 indirect calls. The bench rotates row-zero offsets among 0, 4, 8 and 12 bytes within aligned storage. Those alignments are reconstructed because the capture records logical pixels and strides, without pointer addresses.

The full-decoder benchmark opens and warms one single-thread `AVCodecContext` per arm/sample. Its timer covers flush, packet submission, frame retrieval, delayed-frame drain, frame release, and a sample of each frame. The elementary stream is demuxed into retained packets before timing. File I/O, decoder setup, capture logging, byte-for-byte output verification and CLI startup are outside the timed interval.
