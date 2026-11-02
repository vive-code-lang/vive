# DefraDB frame and cursor clocks

These two source-pinned studies time one repeated query call over a prepared word frame. The limit policy receives five words and the backward cursor receives four. Both use the original `CLOCK_MONOTONIC` C host, which checks an independently computed output digest.

| Study | Parent Core | Selected Core | Paired placement observations | Language-control observations |
| --- | --- | --- | ---: | ---: |
| [Required entry spans](entry-spans.json) | `8c190fcb` | `f9f35e72` | 6,144 | 1,742 |
| [Fixed word loads](fixed-loads.json) | `fe16c8de` | `9187b7a3` | 4,992 | 1,742 |

The placement driver links each parent and selected public entry at residues 0, 16 and 32 modulo 64. It times both issuers over the same inputs and alternates their positions. The entry-span source includes the six additional empty or truncated limit and cursor shapes. Each study also retains the original search and fixed-read cases.

The separate language-control driver keeps each program’s original link layout. Vive span receives the borrowed word view, Vive scalar receives the fixed fields individually and Vive copy runs the previous allocating query source through the parent issuer. The Rust and C++ controls use the original handwritten bodies. Their checked variants add the original public pointer, extent and overlap checks. The same driver measures 64-, 4,096- and 65,536-word lower, upper and binary searches with its five applicable roles.

A separate allocation audit executes 1,024 calls per shape and role. The raw timing rows retain the arm order, call count, elapsed nanoseconds and output digest. The placement rows also retain the real linked address residue and public symbol extent. The original reported quartiles use inclusive interpolation over the paired ratios. [Source revisions and historical paths](sources.json)

The fresh required-span cursor used 0.867, 0.876 and 0.848 times the parent’s elapsed time at entry residues 0, 16 and 32. The empty cursor at residue 32 took 1.125 times the parent’s elapsed time, with an interquartile range of 1.125–1.125. The full limit frame at residue 16 had a paired median of 1.009 with an interquartile range of 0.955–1.045. The earlier fixed-load pair had full-cursor medians of 0.903, 0.906 and 0.934 at the same residues. Across both studies, all 84 linked residues and symbol extents matched the historical controls. The two copy roles each allocated and freed once per full-frame call. All 57 other allocation rows per study recorded zero events.

## Run

Use Linux x86-64 with Lean 4.19.0, Clang/Clang++ 18, Rust 1.88.0 and the public Vive Git history. The receiver stages its source inputs and builds each historical Core issuer. The original timings ran on logical CPU 68. The default uses 68 when the host affinity permits it.

```sh
./benchmarks/bench study core-entry-span-frame-cursor-clocks --cache "$WORK/cache" --out "$WORK/entry-spans" --cpu 68
./benchmarks/bench study core-fixed-load-frame-cursor-clocks --cache "$WORK/cache" --out "$WORK/fixed-loads" --cpu 68
```

Use `--phase placement` or `--phase controls` for one original driver. `--stage-only` restores the source roles without running their clocks. Each run checks trial order, calls, digests, allocation rows and linked residues against its own historical tables. [Entry-span source report](../../../../core/bench/optimizer/entry-spans/RESULTS.md) · [Fixed-load source report](../../../../core/bench/optimizer/fixed-loads/RESULTS.md)
