# Layer III granule entropy

The registered fixed and float decoders call the same Surface granule scheduler. It reads signed pairs in the three big-value regions, decodes count1 groups, rewinds an overread group, applies the configured recognition flags, and publishes quantized samples through the native specialization's requantizer. The scheduler borrows both reservoir views. The adapter commits the native reader at buffer changes and before publishing the hybrid plane. A numeric refusal retains the last successfully decoded cursor. A DEBUG build also reports each pair or quad symbol.

The [qualification receipt](results.json) records M5 and F89 comparisons with pinned FFmpeg 8.1.1. With configured stock and checked build directories, run the registered observer as follows.

```sh
python3 ports/ffmpeg/mpaudio/entropy/check.py --stock "$STOCK" --checked "$CHECKED" \
    --samples "$MP3_SAMPLES" --work /tmp/mp3-entropy
```

The observer compares all 576 hybrid words, the active and saved reader positions, status, diagnostics and decoded PCM on public files, shortened and damaged frames, and directly constructed granules. It exercises both count1 books, all big-value books, both reservoir spans and the five error-recognition settings. The fixed decoder also exercises a real requantizer refusal. A separate injected-failure probe links against the same scheduler and substitutes its symbol and numeric callees.

```sh
cc -std=c11 -O2 ports/ffmpeg/mpaudio/entropy/refusal_check.c "$LINK/libvive_mpaudio.a" -o /tmp/entropy-refusals
/tmp/entropy-refusals
```
