# Public rational arithmetic

FFmpeg 8.1.1 can use checked Vive for `av_reduce`, `av_mul_q`, `av_div_q`, `av_add_q` and `av_sub_q`. The C adapter unpacks the public `AVRational` fields and writes the results. Vive computes the signed products and sums, reduces the fraction, chooses the closest bounded convergent and returns whether the result is exact. FFmpeg’s timestamp step and the standalone probe’s Matroska frame-rate calculation call the same reducer. The probe retains its missing-period and long-period behavior.

On Linux x86-64, the ordinary and ASan/UBSan implementations each matched the pinned public C API on 21,128 reductions and 12,401 four-operation tuples. Cases cover exact ties, signed numerator and denominator, zero and infinity, crossed signs, maximum 32-bit fields and 64-bit extrema. The reference C code negates signed values when taking their magnitude. Vive expresses the signed quotient and field narrowing explicitly. Boundary results match the recorded GCC 13 build, including its behavior at `INT64_MIN`. The checked adapter and client were instrumented. The stock static libraries use their original configuration. [Results](linux.json)

The two tools matched five input rates on files and pipes, including packet PTS, DTS, duration and byte position, reported stream clocks and complete framecrc output. A mutation in the checked reducer changed just the exact fraction 30000/1001. The real ffprobe then reported `time_base=1001/30001`; FFmpeg wrote the same altered clock in its framecrc header. A separate fresh `--enable-libvive-rational` build imported all five checked symbols from its production `libavutil/rational.o` and passed the same ten media cases.

The Linux timestamp suite also matched its stock numerical calls and 13,810 chained updates. File and pipe reads of the standalone probe matched all selected stock fields in eight cases covering 346 packet rows. The double converter, float-bit encoder, nearest-value searches, rational GCD and the public header’s inline operations remain native at this checkpoint.

Counting authored source with `o200k_base`, the five pinned C definitions and their GCD helper use 821 tokens. The checked routines use 1,428 and the C adapter/declaration 450. The two previously separate checked consumers fell from 1,088 to 227 tokens after they began sharing the reducer. These counts cover source text, excluding generated code, builds and test harnesses. [Tokenizer, byte counts and `cl100k_base` results](linux.json)

## Reproduce

Use a stock FFmpeg 8.1.1 build with the rawvideo demuxer, rawvideo codec, framecrc muxer and file/pipe protocols. The Linux results used FFmpeg `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and Vive Core `e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7` with its matching runtime.

```sh
r=ports/ffmpeg/avutil/rational
python3 "$r/build.py" --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/normal"
python3 "$r/build.py" --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/san" --sanitize
python3 "$r/build.py" --stock-build "$STOCK" --native-c "$NATIVE" --out "$WORK/mutant" --mutate-rate
python3 "$r/check.py" --stock "$STOCK" --checked "$WORK/normal" --mutant "$WORK/mutant" \
  --work "$WORK/check" --compiler-revision "$CORE_REV" --report "$WORK/normal.json"
python3 "$r/check.py" --stock "$STOCK" --checked "$WORK/san" --mutant "$WORK/mutant" \
  --work "$WORK/check-san" --compiler-revision "$CORE_REV" --sanitize --report "$WORK/san.json"
```

For a new configured build, apply `ffmpeg.patch` to the upstream source. Supply `--enable-libvive-rational --extra-cflags="-I$WORK/normal" --extra-ldflags="-L$WORK/normal"` to configure. The result retains FFmpeg’s public C ABI. [Upstream source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libavutil/rational.c) · [License](../../upstream/licenses/COPYING.LGPLv2.1)
