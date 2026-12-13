# Vector transfer and relative reserve

`vector_append(edit receiver donor)?` moves every donor element to the end of the receiver in order. The donor stays usable with its original allocation. For example, appending `[c, d]` to `[a, b]` gives `[a, b, c, d]` and `[]`. Splitting the result at index 1 leaves `[a]` in the original allocation and moves `[b, c, d]` to a new vector. Both operations admit elements with mandatory settlement obligations. [Public transfer operations](../../std/vector_transfer.vive)

| Operation | Success | Refusal |
|---|---|---|
| `vector_append(edit v donor)?` | Returns both vectors. The donor is empty and retains its capacity. | Both vectors retain their original allocations and elements. |
| `suffix := vector_split_off(edit v, at)?` | Returns the original vector with its prefix and a separately owned suffix. Splitting at the length produces an empty suffix without allocating. | The original vector remains intact and the suffix output stays vacant. |
| `vector_reserve(edit v, additional)?` | Ensures space for at least `len + additional` elements. Growth starts at four or doubles capacity, and uses the required total when it exceeds that target. | Overflow or refused allocation leaves the vector intact. |
| `vector_reserve_exact(edit v, additional)?` | Requests the required logical capacity when it exceeds current capacity. A request that already fits leaves the backing intact. | Overflow or refused allocation leaves the vector intact. |

The two transfer procedures reserve all destination space before moving the first element. A single checked compaction loop takes owners from the front and places them in reserved slots. The Lean results establish exactly which source prefix and destination sequence remain. They also prove that the word addition guard accepts precisely representable totals and that a reserved Reference put transfers the original value without changing memory accounting. [Reserve operations](../../std/owned_vector.vive) · [Transfer proofs](Transfer.lean)

In [the transfer client](transfer.vive), `held_transfer` settles the suffix,
receiver and donor after a successful split. Refusal handlers settle the
donor before the receiver. The [lifecycle client](workload.vive) shares
the same nine operations between word and heap-owning elements.

The measurements below belong to the [recorded revisions](source-lineage.json).

## Ownership and refusal

Each of GCC 13 and Clang 18 with ASan and UBSan matched 425 Rust histories and 5,969 allocation histories for append, split, geometric reserve and exact reserve. A separate client with mandatory elements matched 45 Rust and 288 allocation histories. The Reference evaluator checked 246 and 63 outcomes respectively. The type checker rejected passing the same vector as both owners, splitting under a live loan and discarding a vector of unsettled elements. [Vive clients](transfer.vive) · [Stock Rust](stock.rs) · [Fault injection](check.py)

The native address observer checked original payload locations across 5,969 executions per compiler. For append it observed 80 successful calls with spare capacity, 50 successful relocations and 25 refused growth attempts. For split it observed 40 successes without allocation, 72 successes with a new suffix allocation, 80 invalid indices and 36 refused allocations. Native growth was forced to relocate. On every refusal both the backing and live payload addresses were preserved. These observations supplement the cursor model.

## Complete public lifecycles

The matched comparison used two public Vive implementations and stock Rust 1.88. Each reserves or grows the vector as specified, pushes words or two-word heap payloads, performs the transfer, then reads and disposes both vectors by popping them. Each size, element type, operation and link order has all six arm permutations. At 4,096 and 65,536 elements, 432 of 623 complete triples were admitted. All 1,296 admitted children had zero sampled busy ticks on the SMT sibling and at least 98.01% CPU time relative to wall time. Clang 18.1.3 and Rust 1.88 target x86-64-v3. [Vive lifecycle](workload.vive) · [Rust lifecycle](clock.rs) · [All times, quartiles and comparisons](results/growth-comparison.tsv)

| Lifecycle at 65,536 elements | Word Vive / Rust | Heap-owning Vive / Rust |
|---|---:|---:|
| Build two halves, no transfer | 0.971 / 0.999 | 1.013 / 0.998 |
| Append into spare capacity | 0.975 / 1.000 | 1.012 / 0.993 |
| Append with one resize | 0.963 / 0.982 | 1.029 / 1.020 |
| Split in the middle | 0.969 / 1.041 | 1.012 / 1.000 |
| Split at zero | 0.938 / 0.970 | 1.027 / 1.022 |
| Split at the end | 0.964 / 1.039 | 1.023 / 1.004 |
| Push from zero capacity | 1.038 / 1.043 | 1.007 / 0.998 |
| Reserve and fill the last quarter | 0.973 / 1.033 | 1.176 / 1.171 |
| Reserve exactly and fill the last quarter | 0.972 / 1.028 | 1.176 / 1.161 |

The two numbers are median Vive/Rust elapsed ratios for driver-first and kernel-first linking. The heap-owning reserve-and-refill cases remain 16–18% slower than Rust in these workloads. All 36 language pairs matched the expected number of allocations, releases, backing resizes and payload allocations. Four grow-from-zero pairs used a different initial allocator entry point. [Allocator counts](results/allocations.tsv)

Calling the general reserve procedure from every push changed both existing truncate/clear objects and all four timed Vive binaries. Sharing the geometric growth calculation while keeping the spare-capacity push check restored those original objects and binaries byte for byte. The candidate introduced no case with a median slowdown of at least 5% in both layouts and both interquartile ranges above equality. The first implementation also has a separate 576-pair comparison with Rust. [First implementation versus stock](results/direct-ratios.tsv) · [Measured and published source histories](source-lineage.json)

From `core/`, build with `lake build vive nativeC Vive.Core.Compaction`. Run `python3 bench/vector-transfer/check.py --sanitize` and `lake env lean bench/vector-transfer/Transfer.lean`. Run `CC=clang-18 python3 bench/vector-transfer/measure.py --out /tmp/vive-transfer --cpu <free-cpu>` for the full clock. Omitting `--cpu` runs digest, Reference and allocator controls. [Three-arm replay](compare.py)
