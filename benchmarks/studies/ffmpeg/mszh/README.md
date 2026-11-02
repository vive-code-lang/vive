# Registered MSZH decode through FFmpeg's back-pointer function

The three FFmpeg 8.1.1 commands decode the original 32-frame AVI once or repeat it eight times. Stock uses FFmpeg's `av_memcpy_backptr`. The first checked implementation doubles the available history through adjacent byte windows. The selected implementation adds repeated-word fills for distances 1, 2 and 4. All three use the same libavcodec MSZH decoder and libavformat AVI demuxer. The ordinary single-view byte loop was a separate leaf and compiler control. [Historical study](../../../../ports/ffmpeg/avutil/backptr/README.md) · [First implementation](../../../../ports/ffmpeg/avutil/backptr/results/first.vive) · [Selected implementation](../../../../ports/ffmpeg/avutil/backptr/backptr.vive)

Preparation compiles the original media author, builds the two checked exports with one Core issuer and relinks them into separate copies of the stock CLI. The media author writes the independent 49,152-byte BGR24 display oracle for the 32 pictures. The runner checks every byte for both 32 and 256 frames before starting a clock. A separate observed Linux build checks 384 calls to the selected callback and 48,688 copied bytes. The timed products use the ordinary callback. [Media author](../../../../ports/ffmpeg/avutil/backptr/media.c) · [Registered substitution](../../../../ports/ffmpeg/avutil/backptr/ffmpeg.patch) · [Original qualification](../../../../ports/ffmpeg/avutil/backptr/check.py)

The public CLI times include process startup, demux, decode and null output. The default six timed blocks cover all six arm orders. Use 24 blocks for the historical repetition count or zero for complete pixel checks. The new receiver also records child CPU time, resident memory and executable size. The G.723.1 client in the original release supplied functional evidence only. [Original command and balanced schedule](../../../../ports/ffmpeg/avutil/backptr/measure.py) · [Original paired observations](../../../../ports/ffmpeg/avutil/backptr/results/selected.jsonl.gz)

## Run

On the Xeon Platinum 8573C, 24 balanced blocks per input put the selected implementation at 1.013× stock wall time for 32 frames and 1.003× for 256. All three products returned the authored pixels. The Linux callback observer confirmed the original call and byte counts before timing. [Full process observations](xeon.json.gz)

Supply the pinned FFmpeg 8.1.1 source at `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and a built Core `nativeC` with its runtime headers. The historical back-pointer sources and FFmpeg patch are read from public Vive commit `c726ceaf3642c74742bd6357ca84a007c53e4e0a`. `--stock-build` can reuse a configured static FFmpeg build containing MSZH, AVI, rawvideo and null output.

```sh
python3 benchmarks/studies/ffmpeg/mszh/replay.py --prepare \
  --ffmpeg-source /path/to/FFmpeg-8.1.1 --compiler /path/to/core/.lake/build/bin/nativeC \
  --cache /tmp/vive-mszh
./benchmarks/bench study ffmpeg-command-mszh-backptr --cache /tmp/vive-mszh --rounds 6
```
