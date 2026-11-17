# Pooled decoder frames

`--enable-libvive-progressframe` sends FFmpeg's ProgressFrame and ThreadProgress interfaces to Surface. A ProgressFrame owns a share in a pool entry. Copies share the same AVFrame and progress counter, and the last release resets both for the next picture. [pool.vive](pool.vive) handles reference replacement, buffer refusal, pool registration, entry reset and destruction.

[signal.vive](signal.vive) compares signed progress values, checks for completion before taking a mutex, and wakes waiters when the producer publishes new work. It supports a no-op counter for decoders operating without frame threading. The native adapter supplies C11 atomics, conditions, FFmpeg frame allocation and reference counting. HEVC, VP8, VP9, FFV1 and PNG are among the decoders that use the pooled interface.

```sh
export PYTHONPATH=ports/ffmpeg
w=/tmp/vive-progressframe
for mode in stock vive; do
  python3 -m avcodec.progressframe.build "$mode" --core core --out "$w" --archive "$FFMPEG_ARCHIVE"
  make -C "$w/$mode" SAMPLES="$FATE_SAMPLES" fate-hevc fate-vp8 fate-vp9
done
python3 -m avcodec.progressframe.check "$w/stock" "$w/vive"
```

The direct comparison covers partial pool-entry allocation, aliasing, self-replacement, destructor order, AVFrame reuse and native buffer refusals. Two real threads wait at different thresholds through both the standalone counter and aliases of the same pooled picture.
