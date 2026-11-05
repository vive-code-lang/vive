# Signed packet-field costs

The frozen checked formatter took 1.152–1.168× Clang C++ time on M5 and 1.151–1.154× Rust time on Xeon for the six original signed-extrema records. Ordinary packet prefixes were faster than both controls in the original paired runs. Each row below gives the time ratio at seeds 104729 and 151331. [Native packet observations](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/ffmpeg/checksum-prefix/native.json.gz)

| Checked implementation | M5 / Clang C++ | Xeon / Rust | Xeon instructions per extrema prefix |
|---|---:|---:|---:|
| Frozen checked formatter | 1.152× / 1.168× | 1.151× / 1.154× | 1,448.9 |
| Share the decimal count | 1.104× / 1.127× | 1.102× / 1.103× | 1,339.5 |
| Compare magnitude with powers of ten | 1.043× / 1.062× | 0.990× / 0.999× | 1,356.5 |
| Write two digits per division by 100 | 1.041× / 1.039× | 0.950× / 0.924× | 1,265.9 |

The original packet formatter counts digits up to the field width to determine its padding. Its shared decimal writer then divides again to find the last digit position and once more to emit digits backwards. The first control shares one full count between padding and writing. The second replaces only that count loop with a comparison tree for the 19 possible unsigned magnitude lengths of a signed 64-bit word. On Xeon the second control reaches Rust parity, even though its guest instruction count is higher than the shared-count control. Removing the serial quotient chain accounts for more of the time than removing instructions alone. [Checked source control](shared_count.vive) · [Source generator](decimal.py) · [Marked instruction observations](qualification.json.gz)

The third control keeps the comparison tree and changes only digit emission. It divides by 100, forms both ASCII digits and writes them with one checked big-endian two-byte store. On M5 its time was 1.039–1.041× Clang C++ time. The magnitude tree alone was 1.043–1.062×. Wider conversion adds overhead on short fields. On the real M5 video packets, the two-digit version took 1.702–1.837× the original checked time. A width-sensitive implementation can keep the short packet case as its control. [Paired clocks for all three shapes](qualification.json.gz)

Issue #236 tracks both measured routes. The Xeon acceptance uses the Rust baseline for width calculation, and the M5 acceptance uses the Clang C++ baseline for wide digit emission. [Wide decimal formatting issue](https://github.com/vive-code-lang/vive/issues/236)

The single-count change matched all 840 complete acceptance/refusal outputs checked across the original C++, Rust and Vive arms. The threshold form matched 7,320 exact capacity and magnitude-boundary outputs. The two-digit form matched 11,160, including 32 deterministic full-word input records. Each comparison checked the returned outcome, written-length slot and all 128 destination bytes. The Xeon instruction counts mark only the public formatter and its callees. Subtracting 48-call from 96-call runs removes the fixed complete-wire preflight. [Capacity and instruction evidence](qualification.json.gz) · [Marked Callgrind runner](instructions.py)

Build a control with the frozen issuer and the native case’s recorded Clang flags. The same emitted C can be carried to the second host with `--c`.

```bash
case='ffmpeg-framehash-prefix-*'
./benchmarks/bench check "$case" --before "$BEFORE" --after "$AFTER" --out /tmp/frame-prefix
diagnostic=benchmarks/studies/ffmpeg/reservation_products/formats/checksum-muxers/diagnostics
library=$(python3 "$diagnostic/decimal.py" --issuer "$AFTER/core/.lake/build/bin/nativeC" \
  --built /tmp/frame-prefix --method paired_digits --out /tmp/frame-prefix-pair)
./benchmarks/bench run "$case" --built /tmp/frame-prefix --variant paired_digits "$library" --quick
```
