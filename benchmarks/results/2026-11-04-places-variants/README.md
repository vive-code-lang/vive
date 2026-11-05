# Typed places, stored alternatives and checked windows on M5 Max

Five existing programs compared Vive at `ca894c857` with the compiler and libraries at `19c22c64f`. Each program ran three ways. **Before** uses the old compiler and sources. **Compiler** uses the new compiler on the old sources. **After** uses the new compiler and migrated sources. Direct comparison of the Mach-O instruction sections with `otool -t` found identical bytes for Before and Compiler on all five programs. The migration changed the generated code.

The machine ran macOS 26.7.2 on an Apple M5 Max with Apple Clang 21.0.0. Core used its pinned Lean toolchain. All three native arms used the same Clang, C11 mode and `-O3`.

## Generated-program runtime

Each executable linked all three versions, exercised all six arm orders and checked the result checksum on every round. Each link order has 30 paired rounds per program. The table shows median nanoseconds per call in the first executable and median paired change in both executables. A negative change means less time. Reversing the link order tests whether an apparent gain survives changes in code placement.

| Workload and timed operation | Before, ns | After, ns | Paired change | Reversed link order |
|---|---:|---:|---:|---:|
| B-tree set replacement with owned keys | 848.19 | 799.62 | −6.0% | −1.0% |
| Hash table with a stored key policy | 1,512.75 | 1,519.88 | +0.6% | +0.3% |
| Occupied and vacant map entries | 39.97 | 41.67 | +3.9% | −1.7% |
| BMP header with RGB and alpha masks | 5.27 | 5.02 | −5.0% | −2.2% |
| Swap two rows and read a four-byte field | 3.71 | 3.45 | −5.0% | +2.9% |

B-tree and BMP took less time in both layouts. The direction changed for map entries and record rows. The policy-table difference was below 1% in both. The five kernels bound the scope of these measurements. [First executable](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-04-places-variants/native.csv) · [Second executable](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-04-places-variants/native-reversed.csv)

## Compiler time

Times are median milliseconds over 18 rounds. Every round starts a fresh process, and the input files were warm. Orders cycle through the six permutations. **Check** loads and checks Vive source. **Export** runs the complete Vive-to-C export, including its own load and check. **Clang** compiles that C into an object in a separate process. Adding Check to Export would count admission twice.

| Workload | Check, before → after | Export, before → compiler → after | Clang, before → after |
|---|---:|---:|---:|
| B-tree | 35.15 → 39.12 | 45.08 → 46.62 → 47.39 | 150.56 → 141.96 |
| Policy hash | 15.44 → 19.23 | 21.24 → 22.09 → 25.52 | 94.60 → 96.62 |
| Map entry | 19.58 → 20.63 | 23.18 → 23.24 → 24.23 | 73.89 → 75.05 |
| BMP | 13.41 → 12.98 | 13.46 → 13.29 → 13.88 | 60.23 → 60.15 |
| Record rows | 13.28 → 13.92 | 15.99 → 15.89 → 16.80 | 58.43 → 58.56 |

The largest increase was policy-table export, 4.28 ms between medians. The same new compiler added 0.85 ms to export on the old policy source. The migrated policy resolves both hash and equality through a defaultable generic operation. The timings include admission, specialization and optimization in the same process. [All compiler samples](compiler.json)

## Allocation and size

A separate untimed executable counted allocator calls over 64 identical inputs per workload. The three arms made the same number of calls in every case. Object sizes below count the native instruction section only.

| Workload | Allocations per 64 calls | Before, bytes | After, bytes |
|---|---:|---:|---:|
| B-tree | 1,920 | 7,832 | 7,504 |
| Policy hash | 4,096 | 4,948 | 4,964 |
| Map entry | 160 | 2,716 | 2,700 |
| BMP | 0 | 2,948 | 2,904 |
| Record rows | 0 | 1,112 | 1,132 |

Variants have an inline tag and one active payload. Allocations in the collection kernels include their actual backing stores and keys. [Allocation counts](allocations.csv) · [Native code sizes](code-size.csv)

## Source and correctness

The B-tree set length wrapper went from ten lines to four. Projecting `set.map` supplies the callee's borrowed input directly. The four changed standard-library files contain 176 fewer lines overall. Core compiler sources grew by 1,090 lines and Surface compiler sources by 296 lines, measured against `8b93c3659`. The new code implements field custody, case-dependent ownership, static type-use permissions, checked views and their lowering.

The [Surface clients and complete Core provider](../../../surface/tests/libraries/variant-results/) cover a stored B-tree result and a ticket that stays live across checked arithmetic. The latter exercises cleanup when the arithmetic refuses. The suite selects the provider declarations through the normal tool and executes inline and shared exports on the reference machine and native C. The [Core receiver](../../../core/tests/integration/place_values/check.py) exercises custom equality for an opaque key, partial moves, backing identity, guarded dynamic extents and recursive variant destruction. The B-tree sanitizer receiver separately checked 1,168 set replacement histories against Rust, 3,932 allocation histories and 216 candidate retries. [B-tree receiver](../../../core/bench/btree-order/check_replace.py)

## Replay

Build `vive` and `nativeC` in each checkout, then run the comparison from this directory. The output directory receives the generated C, object files, executables and raw samples.

```sh
python3 compare.py /path/to/before /path/to/after /tmp/vive-places-bench --cc clang
```

`--before-tools` and `--after-tools` select prebuilt tool directories. [Compiler and allocation runner](compare.py) · [Runtime workloads](clock.c)
