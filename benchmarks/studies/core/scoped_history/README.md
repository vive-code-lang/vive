# Strided grid and record operations

The Core grid study measures one call to `byte_rows_relation`. It classifies the byte ranges of two finite row grids as separate, interleaved without overlap, or overlapping. CYUV uses this decision before admitting shared decoder planes. The ten original fixed inputs include equal pitches, a single dynamic peer, unequal pitches, an early overlap and disjoint address ranges. Three additional shapes use the historical 257:1 pitch ratio at 128, 512 and 4,096 rows.

    ./benchmarks/bench list 'core-stride-*'
    ./benchmarks/bench run core-stride-equal-4096 core-stride-right-singleton core-stride-ratio-257-4096 --quick --before "$BEFORE" --after "$AFTER"

The C++ baseline uses the original period-aware control. Rust independently compares adjacent candidate rows when the pitches are commensurate, then falls back to ordered interval traversal for other inputs. The driver varies both starting coordinates, checks every classification against an interval traversal and checks that invalid extents preserve the output. Input construction and those checks precede the timed calls.

The original borrowed Rust compiler studies used three separate source revisions. `8d842a967` is the predecessor, `8958907a` handles equal-pitch cycles, and `26f1f3b4` skips provably irrelevant rows for a singleton peer and unequal-pitch runs. The four-arm native measurement uses the public Core C emitter from each unification revision. [Checked grid source](../../../../core/std/strided_disjoint.vive) · [Cases and native controls](../../../cases/core/optimizer/opt_stride_relation)

## Native comparison

Each row gives median nanoseconds per relation. Both paired windows used 12 blocks and the same four arms. The checked source walks a row at a time inside overlapping envelopes. The period-aware controls use the fixed phase of an integer pitch ratio.

| Host | Seed | Dense rows at 257:1 | Pre Vive | Post Vive | Clang C++ | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| m5 | 20261102 | 128 | 69.84 | 68.57 | 4.16 | 4.0 |
| m5 | 20261102 | 512 | 251.94 | 261.89 | 3.76 | 3.73 |
| m5 | 20261102 | 4096 | 2021.87 | 2011.91 | 3.79 | 3.56 |
| m5 | 7112026 | 128 | 69.35 | 68.22 | 4.46 | 3.91 |
| m5 | 7112026 | 512 | 254.37 | 262.04 | 3.71 | 3.57 |
| m5 | 7112026 | 4096 | 2026.66 | 2021.67 | 3.75 | 3.5 |
| xeon | 20261102 | 128 | 71.64 | 73.29 | 19.96 | 7.79 |
| xeon | 20261102 | 512 | 284.28 | 284.54 | 20.39 | 7.8 |
| xeon | 20261102 | 4096 | 2456.19 | 2454.65 | 20.39 | 7.8 |
| xeon | 7112026 | 128 | 72.07 | 75.06 | 20.46 | 7.79 |
| xeon | 7112026 | 512 | 287.65 | 290.58 | 20.01 | 7.8 |
| xeon | 7112026 | 4096 | 2452.71 | 2455.28 | 19.94 | 7.8 |

The longer cases expose the row-count cost on both compiler revisions. The ordinary cases also include separate envelopes, immediately intersecting rows, singleton views and an unrelated-pitch control. [Paired clocks for every case](grid-results.json.gz)
