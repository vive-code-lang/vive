# MACE registered send/receive instructions

The original client surrounds each AVCodec send/receive with Callgrind collection. It demuxes each full QuickTime FATE movie and preserves a cloned first AVFrame across decoder destruction. Each arm must reproduce the complete framed PCM stream, all 577 decoded frames, the final reference count and the retained frame. That witness is 1,172,524 bytes for mono and 2,331,160 for stereo. Reading the container, writing the witness and checking it run outside the marked region.

The five arms are upstream native C, the shared signed-halfword provider, the first MACE3 byte specialization, the single-call-site specialization and the final reflected index. The high-level source revisions are listed in [the study manifest](study.json). Preparation builds Core `6370c007` and issues all four providers from the corresponding high-level source. The signed and reflected plane objects had identical machine instructions to the archived objects. All 40 original provider-to-native instruction differences reproduced exactly.

```sh
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build mace-held \
  --cache "$CACHE" --archive "$FFMPEG_GIT_TAR" --tool release-archive="$FFMPEG_RELEASE_TAR" --cc clang-18 --jobs 24
./benchmarks/bench study ffmpeg-port-mace-held -- --cache "$CACHE" --job official-mac3-mono --rounds 1 --cpu 79
```

On a Xeon Platinum 8573C, a one-round run of the default movie took 2.44 seconds. Two counts over all eight origin/movie jobs took 36.62 seconds. Every repeated counter agreed. The fresh programs used 214 more guest instructions per complete movie in every arm than the original retained measurements. Re-executing the archived native and reflected binaries reproduced their original counts on this host. The final provider took 1.059–1.065× the native guest instructions. The separate whole-process FFmpeg benchmark measures elapsed time and includes startup and output.

With the original FFmpeg source distributions and media present, rebuilding nativeC and the checked products took 316.01 seconds. A one-round run of all 8 jobs verified 40 complete arm outputs. See [the source-build receipt](results/source-replay.json).

See [the historical counts](historical-ir.json), [the two-run measurements](results/xeon-8573c.json), and [the per-provider comparison](results/paired-historical.json). Each FATE movie is fetched from its URL in the manifest or supplied by `--input mac3-mono=/path/to/surge-1-8-MAC3.mov` and the corresponding names. The held-frame client carries LGPL-2.1-or-later. FFmpeg patch context retains its upstream terms. See [the FFmpeg licenses](../../../../../../ports/ffmpeg/upstream/licenses) and [project licensing](../../../../../../docs/licensing.md).
