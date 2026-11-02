# Checked masked pixel rows

The 16 native cases call the actual two-input threshold or three-input clamp pixel worker. They cover 31- and 320-pixel rows, 8-bit and both 16-bit byte orders, both threshold operations, the captured wide clamp option, a short reference, and an odd output length. Each arm must produce the same success or refusal result, every written pixel, and every untouched byte and guard. The registered AVFilter frame studies retain their own observer and inputs. [Registered filters](RESULTS.md)

The public compilers accept the explicit checked row traversal. The original FFmpeg source used a multi-input zip. The two historical Core issuers can compile both forms, so the six-arm experiment holds the compiler fixed while changing the source form. Its other four arms are pre-unification Vive, post-unification Vive, Clang C++ and Rust. Each value below is the paired median at seeds 20261102 and 7112026. A value above 1 means the numerator took longer.

| Row | M5 walk / zip | Xeon walk / zip | M5 post / historical walk | Xeon post / historical walk |
|---|---:|---:|---:|---:|
| maskedclamp-u8-320 | 1.00 / 1.00 | 1.20 / 1.20 | 1.00 / 0.99 | 0.92 / 0.93 |
| maskedclamp-u16le-320 | 2.20 / 2.16 | 2.40 / 2.40 | 0.99 / 1.00 | 1.00 / 1.00 |
| maskedthreshold-u8-320 | 12.36 / 11.88 | 7.52 / 7.58 | 0.98 / 1.00 | 1.00 / 1.00 |
| maskedthreshold-u16le-320 | 11.70 / 11.58 | 10.83 / 10.78 | 1.01 / 1.01 | 1.00 / 1.00 |
| maskedthreshold-u8-difference-320 | 8.43 / 8.53 | 7.46 / 7.54 | 1.00 / 0.99 | 1.00 / 1.00 |

The complete 8-bit clamp row is a control where the two historical forms have nearly the same cost. The 16-bit clamp and the threshold rows distinguish them. The registered gray8 threshold callback likewise retired 902,151 guest instructions for the public explicit walk and 131,031 for the original zip. The row alone accounts for the callback difference. [Registered instruction counts](RESULTS.md)

## Short inputs and odd lengths

The original zip takes its vectorizable loop when all sources cover the whole destination and the destination ends on a complete pixel. Its fallback checks each pixel. The C++ and Rust controls calculate the complete writable prefix before entering their loops. The prefix intervention preserves the original full-view validity and overlap checks, passes the complete pixel prefix to the same worker, and returns refusal when the original destination was longer. The four short inputs each write 30 complete pixels. Two full 320-pixel controls measure the cost of calculating the prefix.

| Row | M5 bounded zip / zip | Xeon bounded zip / zip | M5 bounded walk / walk | Xeon bounded walk / walk |
|---|---:|---:|---:|---:|
| maskedclamp-short-reference | 0.61 / 0.54 | 0.51 / 0.51 | 0.96 / 1.04 | 1.02 / 1.02 |
| maskedclamp-odd-output | 0.47 / 0.50 | 0.48 / 0.47 | 0.92 / 1.05 | 1.01 / 1.01 |
| maskedthreshold-short-reference | 0.24 / 0.24 | 0.29 / 0.29 | 1.02 / 1.03 | 1.01 / 1.01 |
| maskedthreshold-odd-output | 0.22 / 0.21 | 0.29 / 0.29 | 0.93 / 1.01 | 1.01 / 1.01 |
| maskedclamp-u16le-320 | 1.01 / 1.00 | 1.01 / 1.00 | 1.02 / 1.01 | 1.00 / 1.00 |
| maskedthreshold-u16le-320 | 1.06 / 1.08 | 1.01 / 1.03 | 1.01 / 1.02 | 1.00 / 1.00 |

On Xeon, the bounded clamp zip still takes 1.34–1.39 times the Rust control on the two short rows. The bounded threshold zip beats both native controls there. The full raw paired blocks include these residuals, all sixteen six-arm cases and all output checksums. [Paired row evidence](row-results.json.gz)

The complete-row lowering and the partial-prefix lowering have separate Core issues. [Complete checked maps](https://github.com/vive-code-lang/vive/issues/216) · [Partial pixel prefixes](https://github.com/vive-code-lang/vive/issues/217)

## Run one row

Prepare and check the selected native case with the benchmark CLI. Pass its build directory to the comparison driver. The first source-based run stages the historical compiler inputs and builds the two issuers. A prepared export directory can be reused for subsequent clocks. [Native benchmark setup](../../../../../README.md)

```sh
python3 -I -S benchmarks/studies/ffmpeg/reservation_products/filters/masked-difference/compare_rows.py \
  --built "$MASKED_BUILD" --out "$TMPDIR/masked-row" \
  --case ffmpeg-maskedthreshold-short-reference --prefix-controls --blocks 12
```

The six-arm experiment contains 4,608 observations across both machines. The eight-arm prefix experiment contains 2,304. Each Xeon window ran on CPU 84 while its SMT sibling recorded zero busy ticks. [Source comparison driver](compare_rows.py)
