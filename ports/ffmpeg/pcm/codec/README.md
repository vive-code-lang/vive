# Linear PCM codecs

FFmpeg 8.1.1 calls Vive to initialize, decode and encode 25 linear PCM formats.

The set covers packed signed and unsigned 8-, 16-, 24- and 32-bit PCM, signed 64-bit PCM, 32- and 64-bit IEEE floating point, and five signed planar formats. The planar registrations are `pcm_s8_planar`, `pcm_s16le_planar`, `pcm_s16be_planar`, `pcm_s24le_planar` and `pcm_s32le_planar`.

Vive computes sample and plane sizes, moves samples, handles fragments and decides whether to publish or release each output. A checked `BuiltPcm` value holds an allocated packet or frame until that decision. FFmpeg supplies the codec descriptors, public send/receive API, native allocations, reference counting and plane views.

From the repository root, set `archive` to the FFmpeg n8.1.1 source archive for commit `239f2c733de417201d7ad3b3b8b0d9b63285b2b1`. Set `out` to an empty build directory.

```sh
(cd core && lake build nativeC)
dir=ports/ffmpeg/pcm/codec
for arm in stock vive; do
  python3 "$dir/build.py" "$arm" --archive "$archive" --out "$out"
done
python3 "$dir/check.py" --build "$out" --work "$out/check" --report "$out/check.json"
python3 "$dir/controls.py" --build "$out" --work "$out/controls" --report "$out/controls.json" \
  --native "$PWD/core/.lake/build/bin/nativeC" --runtime "$PWD/core/runtime"
for arm in stock vive; do
  tests=$(make -s -C "$out/$arm" fate-list | grep -E '^fate-(seek-)?acodec-pcm-')
  make -C "$out/$arm" $tests
done
```

If you have the FFmpeg FATE sample collection, set `samples` to its root to decode the four original QuickTime PCM recordings.

```sh
for arm in stock vive; do
  make -C "$out/$arm" SAMPLES="$samples" \
    fate-pcm_s16be-stereo fate-pcm_s16le-stereo fate-pcm_u8-mono fate-pcm_u8-stereo
done
```

The differential suite retains native packets and frames past codec close, checks partial packet consumption, and compares file and pipe encodes and decodes. It includes exhaustive 8- and 16-bit mono sample patterns and wide integer and floating-point edges. Four source substitutions change actual outputs. A missing drop is rejected by the ownership checker. To repeat with sanitizers, use a fresh output directory and pass `--sanitize` to both builds and the source-control command.
