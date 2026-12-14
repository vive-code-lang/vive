# Range transfers

The library swaps equal-length ranges across two exclusive vectors or disjoint ranges within one vector. The checked buffer copy reads the original half-open range and supports word, f32 and f64 elements. An invalid extent returns both original ranges before the first store. Each successful swap retains the original vector backing and transfers its original elements without allocation.

Use `vector_swap_with_slice(edit left, a, b, edit right, c, d)?` to exchange `left[a..b]` with `right[c..d]`. The four bounds are read-only.

The [word](word.vive) and [owner](owner.vive) clients instantiate the [same transfer cases](ranges.vive). The [timed word client](../../../benchmarks/cases/stdlib/slices/std_slice_ranges_word/timed.vive) brackets the transfer with two clock calls. The word client adds overlapping copies to the shared swaps. The [mandatory resource client](held.vive) settles each resident explicitly.

The Rust 1.88 corpus covers 4,648 input ranges. Across word and owner inputs, the native observer checked 57,658 original positions and 32,326 releases. The mandatory-resource fixture covers 336 histories, including later settlement of moved residents. [Rust and native range tests](check.py) · [Mandatory values and rejected aliases](held_check.py)

On the `943f4c94` issuer at 65,536 words, copying 32,768 words toward a higher overlapping destination took 524,316 instructions versus 24,623 for Clang++ `memmove`. Toward the lower overlapping destination it took 458,772 versus 262,156. These are operation-only counts for the checked scalar loop. [Instruction counts](results/clang-ranges.tsv)

On the `72d9d919` issuer the checked copy took 24,621 instructions toward the higher destination and 262,154 toward the lower destination. The corresponding Clang++ counts were 24,623 and 262,156. Each floating width matched Rust 1.88 in 8,241 bit inspections. The straight-line reference witness took five instructions, or six with a successful or refused copy. [Checked instruction counts](results/scalar-copy-ranges.tsv) · [Floating-bit and fuel fixture](check_scalar_bits.py) · [Snapshot and refusal proofs](CopyWithin.lean)

From `core`, set `RUSTC` to Rust 1.88 and `CC` to a C compiler with address and undefined behavior sanitizers. Run `python3 bench/slice-range-transforms/check.py OUT/core ISSUER`, `python3 bench/slice-range-transforms/held_check.py OUT/held ISSUER`, and `python3 bench/slice-range-transforms/range_cost.py . ISSUER OUT/cost`. Use fresh absolute output paths. The observation and cost scripts read worker names from the manifest issued with each C unit. The cost script outlines only the measured operations. It uses Clang 18, Clang++ 18 and Valgrind.

The [binary32](scalar/bits_f32.vive) and [binary64](scalar/bits_f64.vive) clients [inspect the raw bits](scalar/bits.vive) after a copy. Index `n` reports whether the copy succeeded.

To repeat the scalar checks, run `python3 bench/slice-range-transforms/check_scalar_bits.py ISSUER OUT/bits` and `python3 bench/slice-range-transforms/check_word_copy.py ISSUER OUT/core OUT/bounds`. The second command uses the generated word client from `check.py`.

At 65,536 words the independently timed `72d9d919` copy took 6.65–7.00 μs. Across both link orders it took 0.200–0.211× the scalar library loop's time, and 0.998–1.002× the Clang++ time. Each timed call constructed a fresh checked vector or C++ vector. Only the copy was inside the timed interval. [Paired elapsed measurements](results/scalar-copy-elapsed.tsv)

Run `python3 bench/slice-range-transforms/fresh.py BEFORE_COST AFTER_COST BEFORE_ISSUER AFTER_ISSUER OUT` with the ordinary scalar and checked instruction-profile directories made by `range_cost.py`. It links three implementations in both orders and verifies all 72 digest controls. For example, `OUT/checked/clock-first 65536 0 100` times 100 independently constructed right-overlapping copies and prints the aggregate digest and elapsed nanoseconds. Direction 1 selects left overlap.

## Copying from a disjoint slice

`vector_copy_from(edit dst, first, stop, source)?` replaces the initialized range `dst[first..stop]` with the elements of an equally long shared slice. The checker excludes a source borrowed from the destination, including through an intermediate call. The operation checks both bounds and the length before the first write. It keeps the original allocation and copies floating-point bit patterns, including NaN payloads. [Reference semantics and range proof](../../Vive/Core/Reference/Primitive.lean) · [Reference replay](CopyFrom.lean)

The [word](scalar/copy_word.vive), [binary32](scalar/copy_f32.vive) and [binary64](scalar/copy_f64.vive) clients share the [bulk append image format](../slice-join/README.md#bulk-word-join). The [timed client](scalar/timed.vive) starts and stops the clock around `vector_copy_from` on both success and refusal.

The native suite at `da0a53f3` matched Rust 1.88 across 4,644 histories and checked 99 complete reference images. The checker and native exporter rejected owning elements, unequal scalar types and both direct and indirect attempts to alias the destination. The native tests ran under ASan, LSan and UBSan. [Rust and native receiver](check_from_slice.py)

On a Xeon Platinum 8573C, a 65,536-word copy took 14.8–15.2 µs versus 14.5 µs for Rust and 12.7–13.2 µs for Clang++ `std::copy`. Copying 32,768 interior words took 5.47–5.59 µs versus 5.52–5.59 µs for Rust and 5.54–5.62 µs for Clang++. The full-width f32 copy took 5.90–6.03 µs versus 5.80–6.04 µs for Rust and 5.46–5.48 µs for Clang++. Each of the 48 cells contains eight paired observations. The timed region covers the copy. Setup and readback of the complete source and destination run outside it. [Paired elapsed times](results/copy-from-elapsed.tsv) · [Benchmark](copy_from_perf.py)
