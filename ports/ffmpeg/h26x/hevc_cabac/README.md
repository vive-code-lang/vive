# CABAC decoding

[The binary arithmetic decoder](arithmetic.vive) initializes the interval and reads context-coded, bypass and terminating bins. The H.264 and HEVC model uses a 64-state table and four interval classes. VVC estimates the same interval from two adapting probabilities. All three use the same interval split, normalization and byte refill. A bypass field or a truncated unary prefix runs as a single Surface call. The nominal slice end controls cursor movement. Standalone readers can use FFmpeg’s input padding. AVC macroblock and slice reads use the containing picture’s allocated RBSP, which can hold readable bytes beyond that padding while decoding a damaged macroblock. The cursor can reach one byte past an odd-length input before safe reading holds it there. For unchecked input, FFmpeg’s AArch64 context reader and x86 ordinary bypass reader keep the cursor at the nominal end. The signed bypass reader can still consume padding. The host passes these cursor rules into the same Surface interval and refill operations.

[HEVC syntax](syntax.vive) uses the same arithmetic state for motion differences, partition and reference selection, adjacent-block contexts, QP deltas, SAO, and transform flags. Split flags index transform size. Coded-block contexts use the full depth for chroma and distinguish root from non-root luma. The coefficient decoder shares the transform-skip, RDPCM and cross-component scale context rules. [Probability initialization](initial.vive) derives the 199 per-slice contexts from the slice type and quantizer. [Tile and wavefront entry](entry.vive) orders stream restarts, termination and saved-context transfer, including failed restarts. The FFmpeg boundary supplies its CABAC struct, tile IDs, frame tables and log callback. Coefficient reconstruction has its own provider.

From the repository root, use the pinned FFmpeg 8.1.1 archive and a scratch build directory.

```sh
P=ports/ffmpeg/h26x/hevc_cabac
python3 "$P/build.py" stock --out "$OUT" --archive "$ARCHIVE"
python3 "$P/build.py" vive --out "$OUT" --archive "$ARCHIVE"
python3 "$P/tests/common.py" "$OUT/stock" "$OUT/vive"
```

The direct comparison exercises the actual AVC, HEVC and VVC entry points under both cursor modes. Stock CABAC supplies the independent results. It also exercises the original and checked transform-syntax readers. It compares the decoded value, arithmetic registers, probability state and byte position after every operation, including invalid starts, odd addresses and end-of-input refills. Run the configured `fate-h264`, `fate-hevc` and `fate-vvc` targets with the FATE media corpus to exercise the registered decoders.
