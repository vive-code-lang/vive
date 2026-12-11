# Fused accumulation across immutable byte views

The ordinary compiler recognizes repeated calls that read two stable byte views in groups of eight binary32 values. It scans each complete four-byte representation once in the enclosing caller. A private worker then keeps eight accumulators in registers across the groups. The selection uses checked instructions and their actual success edges. The input program needs no SIMD types, annotations or codec-specific names. [Row and caller selection](../../../Vive/Core/Optimize/FiniteFma.lean) · [Scalar group selection](../../../Vive/Core/Optimize/FmaGroups.lean)

The caller must pass its original descriptors to the row. The byte input analysis must retain them, the host entry must admit the byte loans, and the reachable program must have no foreign callbacks or parallel workers. The scan is conditional on an enclosing bound of at least eight and each byte length divided by 256 being at most that bound. These thresholds control scan cost. The row tests relative four-byte alignment and proves both remaining byte extents before forming an address. Short windows, nonfinite inputs or starting accumulators use the source path, including earlier successful writes. The hardware implementation targets speed-optimized Clang on x86-64 with FMA. [Emitter](../../../Vive/Core/Native/WorkerBody.lean) · [Native lowering](../../../Vive/Core/Native/WorkerBody.lean)

## Whole FFmpeg process

The FFmpeg team compiled unchanged Vive FIR source from `a04af920b5754f74faad3773d961cdfbf0a34900` with the normal `nativeC export` entry. They substituted the FMA3 object into the registered R26 FFmpeg link. Stock, public Vive `07792f6d`, and candidate `c3299302` used the same input and host. Each workload had nine balanced triples. All 81 children completed. Times below are wall-time medians. [Original registered results](registered.json) · [Original elapsed results](elapsed.json)

| Workload | Stock FFmpeg | Public Vive | Candidate |
| --- | ---: | ---: | ---: |
| 16,384-byte case | 3.379 ms | 3.957 ms | 3.695 ms |
| Fixed PCM run | 23.839 ms | 48.788 ms | 38.462 ms |
| Complete movie | 29.436 ms | 54.847 ms | 44.289 ms |

The movie took 19.25% less time than public Vive and 50.46% more time than stock. The complete movie and fixed run each produced the original 6,350,464 PCM bytes. The movie used 443,299,028 guest instructions versus 577,338,833 before. The FFmpeg team also replayed 30,000 direct group inputs, 43,552 strict kernel cases, 265 floating-environment observations, 105 actual callbacks and the invalid-view retry. The standalone group export was byte-identical to the public compiler's C. [Registered run](registered.json)

An earlier per-group compiler prototype (`a0c2f430`) took 102.511 ms versus 62.763 ms for public Vive in its own cohort. A broader direct test found 23 raw NaN-payload differences in 30,000 calls. It was withdrawn. A subsequent handwritten C diagnostic moved the finite scan into the enclosing caller and ran the movie in 47.345 ms versus 60.843 ms for public Vive in that cohort. The table above uses the ordinary compiler.

## Observable state and size

The generic client permutes the formal order of the two views and eight accumulators. It writes all eight results, both cursors and the remaining count into caller storage, including after a refused group. The comparator checks those bytes, the public output, status and MXCSR. It exercises protected page ends, partial groups, offset wrap, read-only aliases, zero and short extents, signaling and quiet NaNs, subnormals, infinities, signed zero and overflow. On Clang 18, 30,000 inputs (26,697 admitted) matched public Vive under both O3 and fatal ASan/UBSan. Two exact-value cases also check the expected result for a full and a partial run. [Source client](accumulate.vive) · [Comparator](check.c)

The full FIR export separately matched 3,000 inputs (2,481 admitted) per profile under Clang O3, fatal ASan/UBSan, Clang without FMA, GCC O3 and Clang Oz. The Clang speed object's GNU `size` text total grew from 15,405 B to 17,089 B. The size profile stayed at 11,886 B, GCC at 29,603 B, and Clang without FMA at 17,300 B. These totals cover the full FIR object.

Only the checked host wrapper confers byte-view separation. The raw rendering defaults to the ordinary worker. The separate raw control emitted the identical 15,536-byte C output as public Vive and matched 1,024 overlapping calls, including the full memory and status words. The guarded follow-up emitted the exact 63,218-byte FIR source used by the measured candidate and the same 29,796-byte generic client. [Raw caller](Raw.lean)

## What Lean checks

The proved geometry covers every four-byte load of each complete group. Rebasing a nested view reads the original reference word. The distinct accumulator indices permit one gather and scatter with the original scalar result. For the reference's actual binary32 `fma`, finite multiplicands and a non-NaN accumulator imply a non-NaN result, including after overflow. The IEEE agreement relation then requires exact bits. Induction preserves this property across every group. Sticky flags combine by union. The Lean results concern the reference operations, while native compilation and platform FP behavior have the physical comparisons above. [Reference proofs](Reference.lean) · [FMA proofs](../../../Vive/IEEE/ArithmeticProofs.lean)

From `core/`, run `lake build +Vive.IEEE.ArithmeticProofs +Vive.Core.Optimize.FiniteFma +Vive.Core.ReadWindowBounds`, then `lake env lean bench/optimizer/finite-fma/Reference.lean`. To compare against an earlier built compiler, pass the two `nativeC` binaries, the candidate runtime directory, and a scratch directory to `python3 bench/optimizer/finite-fma/check.py`. Add `--sanitize` and a Clang with compiler-rt for the sanitizer run.
