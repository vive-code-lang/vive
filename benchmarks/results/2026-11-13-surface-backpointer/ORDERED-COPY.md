# Fitted ordered copies from checked Surface loops

The unchanged [Surface FFmpeg backpointer](../../../surface/tests/algorithms/backpointer/source.vive) now uses the same ordered-copy primitive as the handwritten Core loop. The Core optimizer projects a pair of contiguous reads and writes with matching layouts. A fitted view bounds its origin and cursor. Together with the trip limit, this can establish that additions used by source guards do not wrap. After copying a prefix, the original instructions execute the final fitted iteration and recover its scalar outputs from the live backing. A guard that can actually fail still observes all earlier writes. [Implementation](https://github.com/vive-code-lang/vive/commit/8ae5664cb16a5e1e3fd06e8dc7832755a0caaabc)

## Native execution on Apple M5 Max

Median ns per complete call. Twelve blocks per link order interleaved the old and new compilers' inline and shared Surface products, handwritten Core and pinned FFmpeg n8.1.1. Two object link orders, fourteen shapes and six arms gave 2,016 samples with independently checked results. Both compilers consumed identical checked Core source.

| Period / bytes | Prior Surface inline | New Surface inline | New Surface shared | Core byte loop | Stock FFmpeg |
|---|---:|---:|---:|---:|---:|
| 1 / 128 | 120.8 | 15.7 | 15.5 | 14.5 | 3.7 |
| 17 / 128 | 37.7 | 13.2 | 13.5 | 12.0 | 8.2 |
| 17 / 4,096 | 1,008.1 | 48.0 | 48.7 | 46.8 | 43.8 |
| 64 / 4,096 | 122.4 | 41.8 | 41.7 | 40.7 | 38.8 |
| 64 / 4,097 | 101.1 | 42.5 | 42.6 | 41.1 | 38.9 |
| 11 / 2,023 | 498.3 | 32.6 | 32.5 | 30.1 | 30.5 |
| 31 / 3,149 | 774.1 | 46.4 | 46.8 | 44.8 | 40.2 |
| 73 / 4,085 | 169.1 | 45.2 | 42.9 | 42.9 | 41.2 |

The last three periods were new to this study. At 17/4,096 the median of the within-block inline speedups was 21.60× and 20.67× in the two link orders. The former slowdown at exact multiples of 64 was absent. Stock FFmpeg retains its faster short-period paths.

## Native execution on Intel Xeon Platinum 8573C

A fresh Linux build of Vive emitted byte-identical C for both new Surface call modes. Clang 18.1.3 and GCC 13.3 compiled the same old/new C. Each compiler ran the real 552 Reference and 1,656 native correctness observations, then 600 clock samples across twelve shapes. The timer used an allowed, fixed logical CPU. The Linux clock included the ordinary Core arm. The stock FFmpeg timing above was measured on M5.

| Compiler / period / bytes | Prior Surface inline | New Surface inline | New Surface shared | Core byte loop |
|---|---:|---:|---:|---:|
| Clang / 17 / 128 | 26.1 | 28.1 | 27.9 | 27.8 |
| Clang / 17 / 4,096 | 686.7 | 99.4 | 99.2 | 99.4 |
| Clang / 64 / 4,096 | 136.3 | 48.8 | 48.8 | 48.4 |
| Clang / 31 / 3,149 | 520.6 | 79.5 | 78.8 | 78.6 |
| GCC / 17 / 128 | 100.5 | 29.2 | 29.1 | 29.1 |
| GCC / 17 / 4,096 | 2,822.4 | 102.8 | 102.7 | 102.7 |
| GCC / 64 / 4,096 | 2,807.1 | 51.7 | 51.4 | 51.8 |
| GCC / 31 / 3,149 | 2,157.3 | 83.4 | 83.5 | 83.0 |

On Xeon/Clang, the old 17/128 case was faster. The within-block new/prior median was 1.078 (interquartile range 1.034–1.101). The new path cost about the same as the generic Core loop. M5 and Xeon/GCC improved on that same shape. These results do not establish a target-independent cutoff.

## Compiler cost and native size

Twelve alternating rounds across six exports on the M5 timed fresh Core native export processes and a separate Apple Clang 21 O3 object build. The baseline was rebuilt from Git revision `64e31974f`; it emitted the same backpointer C as the baseline compiler used for timing. Source lowering was identical across the two compiler revisions.

| Export | Core to C, ms old → new | Clang C to object, ms old → new |
|---|---:|---:|
| Surface inline | 27.76 → 26.53 | 46.61 → 45.81 |
| Surface shared | 27.20 → 25.79 | 47.80 → 46.60 |
| Independent two-byte field copy | 27.26 → 26.10 | 48.71 → 54.35 |
| Data-dependent refusal | 27.00 → 25.82 | 49.30 → 48.89 |
| Ordinary Core byte loop | 27.02 → 25.60 | 43.90 → 43.67 |
| std.be generic read | 28.22 → 28.24 | 37.63 → 39.76 |

The data-dependent refusal, ordinary Core byte loop and std.be emitted identical C before and after. For the two-byte copy, the linked-in ordered overlap helper increased Clang object compilation time. Backpointer Mach-O text grew from 408 to 1,148 bytes at O3. It stayed 176 bytes at Os and 144 bytes at Oz. The independent two-byte field grew from 724 to 1,200 bytes at O3 and stayed 176/180 bytes at Os/Oz.

## Correctness

Each of the four M5 Surface builds (two call modes, Clang O0/O3) matched the original **25,740 valid stock FFmpeg cases** and preserved caller data and outputs on **25,155 short and two extreme calls**. The twelve manual cases ran through each Reference and native route. Six additional narrow-value and narrow-index histories retained the exact earlier writes when later checks failed.

Across the independent Core matrix, 552 Reference and 1,656 native calls checked complete mutable backings, output sentinels and unaligned starts. It includes a two-byte field copied at one-byte displacement, a two-byte field with gaps between successive elements, a rejection after a completed store and an unrelated unsigned addition that wraps on a later iteration. Only the contiguous same-layout field selected the newly fitted transfer. The strided case kept its existing fitted map; data-dependent and unrelated wrapping guards kept checked groups. The Lean proofs establish the local bounds on word additions for fitted contiguous spans. Neither these lemmas nor the finite executions prove the full native backend.

## Reproduce the observations

The [raw results and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/guarded-ordered-copy-20261113.tar.gz) include both compiler outputs, clocks, optimizer decisions, initial tool and dependency errors, complete buffers and size measurements. The first Darwin relink used the wrong SDK deployment target; setting 14.0 restored the executable. The first Linux sparse delivery omitted the separate Regolith entry fixture, which was restored from the same Git revision before both complete checks.

```sh
python3 scripts/artifacts.py restore guarded-ordered-copy --from release
packet=.research-cache/evidence/pattern-in-scope/guarded-ordered-copy-20261113
python3 -O "$packet/saved.py" "$packet"
```
