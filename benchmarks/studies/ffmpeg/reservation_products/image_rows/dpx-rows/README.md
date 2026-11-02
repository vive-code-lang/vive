# DPX registered images and raster rows

This study decodes and encodes one complete 1280×720 image with each original FFmpeg 8.1.1 distribution. It reconstructs the seeded GBRP10LE, GBRP12BE and RGB48LE rasters. RGB48LE also runs with a 12-bit coded depth. File and stdin jobs compare every output byte. The historical timed commands write to the null device.

The two-arm jobs compare the repaired native C and checked FFmpeg registrations. The three-arm jobs additionally replace only the checked pack and unpack row objects with the previous revision. The checked program includes the original parser and imagepipe providers. Private source revisions `d624908f79a86f20938583a9449bc02772b98f59` and `1b211e40963a10ea5509326c449eb14c64772be8` are staged from their high-level source and exported by Core `ff4078534545975636b19739b790edbaad074970`. Preparation builds the historical nativeC compiler and runs the original DPX, parser and imagepipe exporters. Clang builds all measured objects on the target machine.

From the project root, prepare the two original source distributions and run a single row comparison.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build dpx-rows \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 24
./benchmarks/bench study ffmpeg-port-dpx-rows -- --cache "$CACHE" \
  --job official-rows-gbrp10le-10-decode-file --cpu 79 --rounds 12 --warmups 1
```

Omit `--job` to run all 56 jobs. The default two-round and full 12-round runs took 5.77 and 21.98 seconds on a Xeon Platinum 8573C. For 10-bit decode, the previous row took 1.64–1.67× the repaired C time and the final row took 0.83–0.85× across both distributions and input transports. See [the fresh report](results/xeon-8573c.json) and [the paired observations](results/paired.jsonl.gz).

With the original FFmpeg source distributions and media present, rebuilding nativeC and the checked products took 249.59 seconds. A one-round run of all 56 jobs verified 136 complete arm outputs. See [the source-build receipt](results/source-replay.json).

The FFmpeg 8.1.1 Git source is `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. The checked imagepipe configuration enables FFmpeg version 3. FFmpeg patch context retains its upstream terms and notices. See [the FFmpeg licenses](../../../../../../ports/ffmpeg/upstream/licenses) and [the project licensing guide](../../../../../../docs/licensing.md).
