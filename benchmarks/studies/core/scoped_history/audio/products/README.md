# Integer resampling and checked FFV1 exports

The integer resampler has two independent measurement boundaries. A direct call produces 128 checked output samples from an original FIR frame. The application receiver replaces the FIR implementation inside FFmpeg 8.1.1 and drives its real `swr_convert` API, including chunking and flush. The FFV1 receivers preserve the selected compiler experiment’s gray and v3 packet, pixel and plane checks. [Measured results](../../../../../results/2026-11-02-history/affine-fir-select-store.md)

## Run a bounded case

Use x86-64 Linux with Clang, Clang++, Rust, GCC, Python 3.11 or later, Make, pkg-config, NASM and Valgrind development headers. Build the current Core compiler with `lake build nativeC` in `core/`. Supplying the pre-unification Core directory adds the fourth language comparison. The benchmark fetches the pinned FFmpeg SDK once, or accepts a configured static build with `--sdk PATH --ffmpeg-source PATH`.

```sh
./benchmarks/bench study core-affine-integer-fir --before-core /path/to/pre/core --blocks 6
./benchmarks/bench study core-affine-swr-stream --before-core /path/to/pre/core --blocks 6
./benchmarks/bench study core-select-store-gray --before-core /path/to/pre/core
./benchmarks/bench study core-select-store-ffv1-v3 --before-core /path/to/pre/core
./benchmarks/bench study core-scoped-audio-historical-regrade
```

Choose a persistent output directory with `--out`. The first call builds the pinned historical compilers, then exports each actual procedure and links the providers and executables. The compiler cache is shared across these studies. Pass `--compilers PATH` to reuse an existing prepared cache. Pass the resulting `--built /path/to/output/build` on subsequent FIR or FFV1 calls to reuse that family’s products. Each timing result retains arm order, actual iterations, process CPU and wall time. Append `--original --blocks 12 --seed 20261102` and repeat with seed `7112026` for the full measured inputs.

| Receiver | Bounded default | Original option |
|---|---|---|
| `core-affine-integer-fir` | 16 × 128-sample checked FIR frames at O3 | All 16 at O2 and O3 |
| `core-affine-swr-stream` | Eight stereo configurations, 2,048 input → 1,882 output frames | 48,000 → 44,100 frames per stream |
| `core-select-store-gray` | Three-frame prefix, 65×37, encode/decode at O3 | Seven frames, three sizes, encode/decode at GCC O2/O3 |
| `core-select-store-ffv1-v3` | Two-frame Rice encode/decode prefix | Six frames × three repetitions, Rice/range/custom10, encode/decode at GCC O2 |
| `core-select-store-issuer` | One whole `nativeC export` | Seven exports twice per compiler |
| `core-scoped-export-profile` | Four live compiler controls and the first prepared root pair (CID text `encode`) | `--full` runs the controls serially and reads all seven original root pairs |
| `core-scoped-compiler-products` | Selected direct FIR, CID and FFV1 C exports | All 93 C products from three reconstructed compilers |
| `core-integer-fir-mode-specialization` | Two contrasting original callback inputs | All 16, dynamic/width/endian/combined checked dispatch |

## Inspect a difference

The 16 direct names encode sample width, byte order, interpolation and tap count. The eight stream names encode sample width, tap count and interpolation. The stream uses two planar channels, 48 kHz to 44.1 kHz, and the original 257/691/384/773-frame input cadence. Its short receiver checks the entire flushed output against stock FFmpeg and the interior of each plane against the original full stream. The direct receiver checks every returned byte.

`core-select-store-issuer` profiles the CID text encoder once for each supplied compiler, using up to four available CPUs. Each issuer produces its own complete C unit and whole-process Callgrind tape. `--original` selects all seven roots twice and runs them serially by default. `--jobs N` sets the maximum concurrent profiles for either schedule.

The original stream has seven arms. `parent` is the pre-affine compiler’s FIR. `production` is the adjacent affine-window compiler. `null` repeats the identical production binary. `vive`, `rust` and `cpp` supply independent workers behind the same checked callback wrapper. `stock` uses FFmpeg’s native implementation. The frozen `before` and `after` providers are exported afresh from the same pinned application. The direct receiver uses the same implementations and the original multi-operation measurement driver.

```sh
./benchmarks/bench study core-affine-swr-stream --original --built /tmp/stream/build --events callbacks
./benchmarks/bench study core-affine-integer-fir --original --built /tmp/stream/build --events instructions
./benchmarks/bench study core-integer-fir-mode-specialization --original --events both --blocks 12
./benchmarks/bench study core-select-store-issuer --original --jobs 4 --before-core /path/to/pre/core --after-core core --out /tmp/export
./benchmarks/bench study core-scoped-export-profile --profiles /tmp/export --before-core /path/to/pre/core --after-core core
```

Callbacks are counted in separately linked observed executables. Instruction runs mark only the driver’s original interval. FFV1 v3 reports complete process and checked-plane clocks plus plane calls. Compiler instructions cover the entire one-shot export, including startup. `core-scoped-export-profile` measures the usage refusal and a one-word checked export on both compilers, then reads exclusive Callgrind costs from a matched application root pair. The four independent controls run concurrently on up to four available CPUs. `--jobs 1` runs one control at a time. `--full` restores the original serial control schedule and all seven pairs. The source and generated C in each output directory can be inspected alongside the matching profiles.

## Original sources and comparisons

[sources.json](sources.json) lists the public port revision, all seven export operands, the FFmpeg source and the three historical compiler revisions. The compiler receiver reconstructs these three experiments from the public base and retained source patches using Lean 4.19.0. FFV1 replay exports all 34 decoder, encoder and AVI entries from each selected historical or frozen compiler. `core-scoped-compiler-products --original` rebuilds all 93 C products and checks their recorded sizes. Its `--reference DIR` option compares their complete bytes against a previous output directory. The original byte oracles are retained in the source-host evidence. The historical broad select/store trial was superseded by the selected candidate. Its 24 timed mixed FFV1/WebP cells stay in the historical regrade. The selected trial’s 39 WebP outputs and 15 gray outputs are functional observations.

The original process samples and registry rows are in [historical/events.json.gz](historical/events.json.gz). The historical regrade recalculates their exact paired medians and 95% intervals, checks the per-root admission/product counts and summarizes the seven whole-compiler instruction comparisons. [Source notices](NOTICE.md)
