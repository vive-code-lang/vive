# AVExpr and GEQ performance

These studies run FFmpeg 8.1.1’s expression parser and evaluator and its registered GEQ video filter. Each study checks the complete native result, then counts instructions inside the original FFmpeg function with Callgrind. The quick selection uses one source distribution and one or two inputs. The complete selection repeats every active historical mark on both the Git tag and the official release.

| Selector | Marked work | Complete observations |
| --- | --- | ---: |
| `parser` | One `av_expr_parse` call on six accepted or refused expressions | 36 |
| `bitwise` | 3,840 `av_expr_eval` calls on integer, fractional, wide or out-of-range operands | 48 |
| `integrals` | `geq_filter_frame` on two R210 frames, with ordinary, integral or nested expressions | 24 |
| `sampling` | The previous and selected checked integral samplers at interior and reflected coordinates | 32 |
| `output` | `slice_geq_filter` producing gray8, gray16 or gray float pixels | 144 |
| `frame` | `geq_filter_frame` transferring the prepared frame and executing the expression | 36 |
| `pixels` | Whole, nearest, fractional and integral sampling on typed planes | 84 |
| `alpha` | Separate `geq_init` and `geq_filter_frame` marks on default or explicit opaque alpha | 120 |

The FFmpeg products use nine recovered source snapshots and the common historical Core issuer. The maintained source patches stage those exact inputs from public Git revisions. Each FFmpeg C control uses the corresponding registered source and provider configuration. Some original cohorts compare successive checked implementations. The 31×17 and 320×180 images exercise short boundaries and the same registered operations on larger planes.

## Run and inspect a study

Run these commands from the repository root on x86-64 Linux with Lean, Lake, Clang 18, GNU make, binutils, pkg-config and Valgrind installed. Preparing the shared static SDKs is a one-time build. The source preparer retrieves the pinned FFmpeg sources and stages the historical issuer from the repository.

```sh
export VIVE_FFMPEG_CACHE=/tmp/vive-ffmpeg-expressions
prepare=benchmarks/studies/ffmpeg/reservation_products/prepare.py
python3 "$prepare" build expressions --cache "$VIVE_FFMPEG_CACHE" --cc clang-18

./benchmarks/bench study ffmpeg-avexpr-parser-instructions
./benchmarks/bench study ffmpeg-geq-pixels-instructions
receiver=benchmarks/studies/ffmpeg/reservation_products/filters/expressions/receiver.py
python3 "$receiver" pixels --list
python3 "$receiver" pixels --origin git --shape grayf32le-whole --check-only
python3 "$receiver" pixels --origin git --shape grayf32le-whole --out /tmp/geq-float.json
python3 "$receiver" pixels --all --workers 4 --out /tmp/geq-pixels.json
```

To reuse prepared SDKs, pass `--tool git-sdk=PATH --tool official-sdk=PATH` to the build command. `--arm` on the preparer or receiver selects an individual provider. The integral and coordinate studies read the public FFmpeg FATE R210 clip. Supply a local copy with `--r210 PATH` on the receiver. The other inputs are bundled bounded raw frames or fixed expression text.

The per-field results pair original and fresh guest instructions and record output lengths and oracle provenance. The 49 historical zero counts came from missing markers in stripped binaries. The regular receiver selects the 524 active marks. Of those, 249 fresh counts exactly equal the historical counts. The two cohorts remain independently inspectable. The native AVExpr clients check the observable floating-point flags. Callgrind can suppress flags or change an upstream out-of-range cast, so those known guest differences are separately recorded for the corresponding original actor and input. GEQ checks the complete media bytes in normal and instrumented execution. Its output conversion study also checks the stored pixel files directly.

The integral oracles use the original matched registered C and checked R210 programs. An independently configured FFmpeg build used different scaling before GEQ. The frame-transfer input already contains the prepared raw planes, so the earlier matched C program can grade the same bytes. Default-alpha rows retain each provider’s observed output because the prior and corrected providers intentionally differ. [Qualified fields](qualification.json) · [Original measurements and command arguments](originals.json.gz)

## Compare the native operations

Eight portable cases isolate the same checked integral-row and host-long bitwise operations under both frozen Core issuers, Clang++ and Rust. They measure elapsed time per pixel or evaluation. The integral rows use captured sample bytes and a prepared preceding plane row. The bitwise cases compare the signed conversion domain, operation results and floating-point flags. [Integral row](../../../../../cases/ports/ffmpeg/filters/ff_geq_integral_row/) · [Bitwise evaluation](../../../../../cases/ports/ffmpeg/filters/ff_avexpr_bitwise/)

```sh
./benchmarks/bench check 'geq-integral-*' 'avexpr-bitwise-*' \
  --before /path/to/before --after /path/to/after --out /tmp/expression-native
./benchmarks/bench run --built /tmp/expression-native --out /tmp/expression-times --seed 902941
./benchmarks/bench diagnose geq-integral-gray16-above --built /tmp/expression-native
```

Both native seeds passed all eight cases on M5 Max and Xeon. The generated procedure bodies are byte-identical across the two frozen compilers on each host. A separate Xeon control keeps the emitted C and provider code intact but compiles the private provider functions in the caller’s translation unit. Admitted AVExpr then runs faster than either independent control. GEQ integral rows also improve, while still costing more per pixel. The registered `av_expr_eval` marker is only 2.9–3.6% above its native C control across the selected pools. [Two-host native results and provider control](qualification.json)

```sh
python3 benchmarks/studies/ffmpeg/reservation_products/filters/expressions/provider_control.py \
  --built /tmp/expression-native --out /tmp/expression-provider
./benchmarks/bench run geq-integral-gray16-above --built /tmp/expression-native \
  --variant inline /tmp/expression-provider/ff_geq_integral_row.so \
  --out /tmp/geq-provider-comparison --seed 902941
```

On macOS the control library uses the `.dylib` extension. The checked native inputs and command-line flags stay the same for all measured arms.

The private-provider experiment and the remaining integral-row cost have separate issue records. The registered filter issue tracks the whole-coordinate sampler and opaque-alpha frames. [Private provider calls](https://github.com/vive-code-lang/vive/issues/209) · [Integral row sweeps](https://github.com/vive-code-lang/vive/issues/210) · [Registered sampling and alpha](https://github.com/vive-code-lang/vive/issues/211)
