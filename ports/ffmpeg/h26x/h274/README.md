# H.274 film-grain synthesis

`--enable-libvive-h274` sends the H.274 capability query and frame synthesizer used by AVC, HEVC and VVC to [grain.vive](grain.vive). It selects the intensity interval for each 8×8 block, advances the seed per 16×16 group, generates signed grain, filters block edges and adds the result to the clean image. An absent component copies its input plane. The original decoder's signed interval index, chroma scale and partial edge blocks all affect observable pixels.

[pattern.vive](pattern.vive) constructs each 64×64 pattern with two integer transforms and attenuates its horizontal borders. The patterns share a process-wide cache. Surface checks and publishes each entry through FFmpeg's mutex and atomic operations. The [adapter](h274_adapter.h) supplies signed AVFrame plane windows and the pinned SMPTE lookup tables. Hash verification in the same upstream file has its own provider.

Set `FFMPEG_ARCHIVE` to the pinned FFmpeg 8.1.1 source archive and `FATE_SAMPLES` to the upstream sample directory. From the repository root, build matched binaries and exercise the registered decoders.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-h274
for mode in stock vive; do
  python3 -m h26x.h274.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
done
python3 -m h26x.h274.grain_check "$w/stock" "$w/vive" \
  --avc "$FATE_SAMPLES/h264-conformance/BA1_FT_C.264" \
  --hevc "$FATE_SAMPLES/hevc-conformance/CONFWIN_A_Sony_1.bit" \
  --vvc "$FATE_SAMPLES/vvc-conformance/CodingToolsSets_A_2.bit"
make -C "$w/vive" SAMPLES="$FATE_SAMPLES" fate-h264 fate-hevc fate-vvc
```

The public frame differential compares return values and backing bytes, including shared buffers, reversed rows and the padding written at partial edges. The stream cases inject film-grain metadata and compare the synthesized frames, metadata, and clean decoded output. To compare every cache entry directly, run the pattern oracle against the stock configuration.

```sh
p=ports/ffmpeg/h26x/h274
s="$w/stock"
cc -std=c17 -O2 -DHAVE_AV_CONFIG_H -I"$s" -I"$s/src" -I"$p" "$p/pattern_check.c" \
  "$w/link/libvive_h274.a" "$s/libavcodec/libavcodec.a" "$s/libavutil/libavutil.a" \
  -lpthread -lm -lz -o "$w/pattern-check"
"$w/pattern-check"
```
