# Safe Rust and C byte-range reduction

On M5, the final safe Rust exporter took 2.44 and 2.49 ns per 128-byte sum. Both paired comparisons with the previous exporter include parity. On Xeon its paired medians were 2.2% and 2.6% slower, with the second seed resolving the difference. The C exporter cut runtime by 60–64% on M5 and about 10% on Xeon. The fitted Rust loop and its scalar fallback increased downstream rustc object-generation time on both hosts.

The existing `opt-byte-range-sum` workload sums 128 bytes per call from a 136-byte view. The driver rotates the starting offset from 0 through 7. The Rust exporter asks for the complete slice with `get(start..stop)` and folds over it. On a short slice the original checked loop handles refusal. This lets rustc choose the reduction width for the target. In a development run on M5, horizontally reducing fixed groups of 16 took 7.53–10.24 ns per call. That intermediate implementation prompted the change.

## Native runtime

Medians are in **nanoseconds per 128-byte call**. Columns A and B used seeds 20261102 and 7112026. Each seed has 36 paired blocks. Six arms rotate through all six measurement positions. Before starting its clock, the driver checks 16 calls against an independent sum and verifies that a short-range refusal leaves the output untouched. All arms produced the same checksum within each block.

| Kernel | M5 A | M5 B | Xeon A | Xeon B |
| --- | ---: | ---: | ---: | ---: |
| Vive to Rust before | 2.42 | 2.54 | 10.38 | 10.34 |
| Vive to Rust after | 2.44 | 2.49 | 10.64 | 10.43 |
| Handwritten Rust | 2.58 | 2.58 | 10.93 | 10.70 |
| Vive to C before | 6.66 | 6.67 | 10.38 | 10.17 |
| Vive to C after | 2.43 | 2.69 | 9.27 | 9.00 |
| Handwritten C++ | 6.65 | 6.68 | 10.42 | 10.34 |

For generated Rust, paired after/before runtime ratios (conservative 95% sign-test intervals, A then B) were M5 1.016 [0.973, 1.030], 1.001 [0.960, 1.032] and Xeon 1.022 [0.987, 1.037], 1.026 [1.006, 1.031].

## Downstream Rust compile time

These are fresh-process `rustc --emit=obj` wall times in **milliseconds** for the generated Rust module and its C-ABI adapter. Each seed has eight before/after pairs with balanced order after one untimed compile per arm. Both arms use the suite's release flags. The clock includes rustc startup, parsing, optimization, code generation and the object write. The Vive export runs before these samples. The dynamic-library link runs separately for the runtime benchmark.

| Generated Rust input | M5 A | M5 B | Xeon A | Xeon B |
| --- | ---: | ---: | ---: | ---: |
| Vive to Rust before | 41.85 | 41.70 | 29.02 | 28.98 |
| Vive to Rust after | 46.09 | 46.14 | 36.35 | 36.18 |

Across each host's 16 paired compiles, after/before ratios were M5 1.097 [1.068, 1.163] and Xeon 1.240 [1.179, 1.286]. The native code section grew from 452 to 764 bytes on M5 and from 408 to 724 bytes on Xeon. Both include the identical C-ABI adapter.

## Reproduction

The generated C and Rust arms use the same two Core revisions. The workload and handwritten controls are identical at those revisions. [Before](https://github.com/vive-code-lang/vive/commit/794e55638a51ff818b74737e46f91f20947b2721) · [After](https://github.com/vive-code-lang/vive/commit/44509ba670315564c451203f617d49bd8a1bae0c) · [Workload and independent controls](../../cases/core/optimizer/opt_byte_sum)

Apple M5 Max used Apple clang version 21.0.0 (clang-2100.4.1.1), rustc 1.96.0 (ac68faa20 2026-05-25), and `-mcpu=native` for Clang. INTEL(R) XEON(R) PLATINUM 8573C used Ubuntu clang version 18.1.3 (1ubuntu1), rustc 1.88.0 (6b00bc388 2025-06-23), and `-march=native` for Clang. Rust used `-Ctarget-cpu=native` on both hosts.

Build the ordinary benchmark products with the suite. Export `sum_range` with each revision's `nativeRust export core/bench/optimizer/byte-loops/loops.vive sum_range`. Save each output as `generated.rs` beside `lib.rs` below and the suite's `opt_support/view.rs`. Compile each adapter with the same flags as the handwritten Rust arm.

```rust
mod generated;
mod view;

#[no_mangle]
pub unsafe extern "C" fn vive_bench_opt_byte_sum(
    p: *const u8, n: usize, start: u64, stop: u64, out: *mut u64,
) -> bool {
    if !view::admitted(p as usize, n, out) { return false; }
    let bytes = if n == 0 { &[] } else { std::slice::from_raw_parts(p, n) };
    match generated::evaluate(bytes, start, stop) {
        Some(value) => { *out = value; true }
        None => false,
    }
}
```

```sh
rustc --edition=2021 --crate-type=cdylib -Copt-level=3 -Ctarget-cpu=native -Cpanic=abort \
  before/lib.rs -o "$BEFORE_RUST"
rustc --edition=2021 --crate-type=cdylib -Copt-level=3 -Ctarget-cpu=native -Cpanic=abort \
  after/lib.rs -o "$AFTER_RUST"
./benchmarks/bench run opt-byte-range-sum --built "$BUILD" \
  --variant rust-before "$BEFORE_RUST" --variant rust-after "$AFTER_RUST" \
  --blocks 36 --sample-ms 2 --seed 20261102 --out "$RUN_A"
```

Repeat with seed 7112026. On Xeon add `--cpu 6`. The compressed data records block order, inputs, checksums, per-arm clocks, call counts and paired ratios. [Raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-unified-loops/safe-rust.json.gz)
