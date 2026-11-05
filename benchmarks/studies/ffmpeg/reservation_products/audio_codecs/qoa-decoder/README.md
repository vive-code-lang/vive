# QOA packet decoding and changing-rate streams

The packet study replays three original FFmpeg FATE recordings through the warmed AVCodec send/receive boundary, then through full file and stdin commands. A separate generated eight-channel stream exercises all output channels. The changing-rate study runs the original custom-AVIO observer and the complete FFmpeg commands on a rate transition, mixed rates and channel counts, and a long fractional-timestamp sequence. Its custom-AVIO clock includes process startup, demux, decoding and writing PCM.

Both FFmpeg 8.1.1 source distributions run the checked and independently repaired C registrations. The initial source is `246e6a427accbe1476bd626ae78e9ff5f7bf7a7a`, and the stream source is `c813347be06a0ec9ebd6384f981ecdc6f34c4b77`. Preparation builds the historical Core compiler, issues the checked packet and stream providers from their high-level source, and links the original AVCodec and AVIO clients. It recreates the seeded synthetic packets. The three FATE recordings are downloaded at preparation, or supplied with an `--input` keyed by the movie stem. Complete native PCM is checked against the retained independent decoder witness. The streaming file/stdin jobs compare the complete FFmpeg-resampled output.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build qoa-decoder \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 24
./benchmarks/bench study ffmpeg-port-qoa-decoder -- --cache "$CACHE" --cpu 79
./benchmarks/bench study ffmpeg-port-qoa-decoder -- --cache "$CACHE" --job git-stream-stdin --rounds 9 --cpu 79
```

On a Xeon Platinum 8573C the default took 0.74 seconds. Nine rounds over all 14 jobs took 14.17 seconds. The checked packet decoder took 0.710–0.714× repaired C in the resident region, and the streaming AVIO command took 0.913–0.922×. Full streaming file/stdin commands took 0.991–1.011×. The fresh resident runs use two complete repetitions per trial, while the original used 24. See [the fresh measurements](results/xeon-8573c.json), [the historical denominators](results/historical.json), and [the paired observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/studies/ffmpeg/reservation_products/audio_codecs/qoa-decoder/results/paired.jsonl.gz).

With the original FFmpeg source distributions and media present, rebuilding nativeC and the checked products took 250.95 seconds. A one-round run of all 14 jobs verified 28 complete arm outputs. See [the source-build receipt](results/source-replay.json).

The reference decoder used for the original FATE and synthetic-PCM checks is pinned at [phoboslab/qoa bc058971](https://github.com/phoboslab/qoa/tree/bc0589710ff6aa2f50e08fb4d0a815d567bc0f3e). The retained repaired FFmpeg C files preserve their original license headers. See [the FFmpeg licenses](../../../../../../ports/ffmpeg/upstream/licenses) and [project licensing](../../../../../../docs/licensing.md).
