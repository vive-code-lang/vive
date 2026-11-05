# Moving native algorithms into checked Vive

The [ownership audit](../../../docs/research/native-code-boundary.md) records the source migrations and retained adapters. We compared [the starting revision](https://github.com/vive-code-lang/vive/commit/367d16c89b80271f0aff138df37a88346da8e43a) with [the qualified compiler and port sources](https://github.com/vive-code-lang/vive/commit/affea4ad066da3cea1d816f5f841faefb83039ce). Both compilers were built from clean Core trees.

## Native runtime

All 113 maintained workloads passed their checksum and outcome comparisons on Apple M5 Max and Intel Xeon Platinum 8573C. The suite ran the old and new Vive implementations, Clang C++ 22.1.8 and Rust 1.97.1 (LLVM 22.1.6) in randomized order. Each case had 24 paired blocks with a 4 ms sample target and seed 47051. The Xeon run used CPU 6.

Generated C changed in 7 of 36 kernels, covering 11 workload shapes. The table shows paired median after/before runtime. Below 1.00 means faster. The two right columns give a second randomized run (seed 6997) for the SHA, DocID and transpose shapes.

| Workload | M5 | Xeon | M5 repeat | Xeon repeat |
| --- | ---: | ---: | ---: | ---: |
| defradb-sha256-parent | 0.959 | 1.002 | 0.959 | 0.993 |
| defradb-sha256-parent-native | 1.004 | 1.000 | 0.995 | 0.987 |
| db-docid-v5-stored-journal | 0.894 | 1.002 | 0.901 | 0.997 |
| db-docid-v5-stored-journal-native | 1.009 | 1.000 | 0.998 | 0.999 |
| h264-nal-plan-short | 1.014 | 1.005 | — | — |
| h264-nal-plan-clean | 1.004 | 1.003 | — | — |
| h264-nal-plan-escaped | 0.998 | 0.991 | — | — |
| ffmpeg-transpose-rgba-padded | 0.999 | 1.009 | 1.002 | 0.998 |
| defradb-docid-early | 0.938 | 1.109 | 0.959 | 1.085 |
| defradb-docid-equal | 1.007 | 1.108 | 0.941 | 1.098 |
| defradb-docid-late | 1.001 | 1.090 | 0.978 | 1.067 |

The median across all 113 workload ratios was 1.000 on each machine. Short DocID comparisons repeatedly took 7–11% more time on Xeon (roughly 0.3–0.5 ns per comparison). Two other full-sweep shifts occurred in kernels with byte-identical generated C. M5 B-tree removal measured 1.127 then 1.000 in a repeat. Xeon wrap/grow measured 1.071 then 1.060. The measurements do not isolate the cause of the latter shift.

## Port and held-out measurements

| Comparison | M5, before → after | Xeon, before → after |
| --- | ---: | ---: |
| APNG output rate per movie, including the adapter | 1.154 → 1.259 µs | 8.175 → 3.187 µs |
| Journal row encoding, per row | 23.03 → 24.90 ns | 21.35 → 24.05 ns |

The APNG probe timed 30 paired batches of 1,024 distinct frame histories and compared each chosen numerator and denominator with the original. The codec probe used 31 paired batches of 65,536 operations with mixed slot widths and compared the frame bytes. These costs measure one file-level decision and one row operation, respectively. Whole-store reopen throughput was excluded. Both revisions rejected the historical wide-store fixture as an invalid complete commit.

The independent transpose oracle exercised 20 held-out layouts (five shapes and 1-, 2-, 4- and 8-byte elements), with 13 randomized address placements per layout. Median paired ratios across layouts were 1.000 on M5 and 0.999 on Xeon. The largest slowdowns were 5.5% on the 105 × 128 four-byte M5 layout and 0.6% on Xeon.

## Compile time

Fresh-process M5 export latency includes launching the compiler, checking a procedure and writing its generated C to a sink. Each row is the median of 25 paired trials after two warm-ups. The native compiler executable measured 44,939,872 bytes before and 44,733,392 after.

| Export | Before (ms) | After (ms) |
| --- | ---: | ---: |
| scalar | 10.51 | 11.02 |
| octet_find_and_rfind | 26.12 | 27.13 |
| transpose | 10.35 | 10.31 |
| byte_order | 10.37 | 11.31 |
| sha256 | 15.12 | 14.14 |

## Functional evidence

- Portable SHA-1 and SHA-256 matched the reference over 48 frames at both `-O2` and `-Os`. Three stream variants covered successful and refused updates. The Xeon finite-FMA probe compared 30,000 inputs with scalar execution, including 26,697 admitted fast-path inputs, with zero mismatches.
- The ambient floating oracle covered the four host rounding modes, sticky flags, invalid inputs and enabled Linux traps. The paired specs passed 226 admission/rejection fixtures, 23 bounded oracle inputs, 47 native storage programs and four native Rust-host inputs.
- APNG passed 28 frame-mode comparisons, 21 transcodes, 21 byte-exact packet copies, six raw rates, pipe and refusal cases. A separate differential probe matched all 2,200 rate choices.
- The Linux DefraDB examples exercised journal records, transactions, batch and registry reopening, and the ordering of all three conflicts between duplicate aliases. The natural-history check matched 23 Go frontiers, 12 Rust frontiers, 35 original blocks and three tombstones.

## APNG stream copying

The [subsequent port change](https://github.com/vive-code-lang/vive/commit/b6732564909d30adcb663b9b21d24f3af3d8168e) moved independent-frame selection, repeated-play limits, scheduler flush and packet delay selection into Vive. The stock APNG suite passed again, including all 21 byte-exact packet copies. An independent oracle matched 1,200 packet selections on each host. The Linux CLI also matched pinned stock output byte for byte for the three files below.

Both the original and final M5 executables were built with Clang 22.1.8. The [raw packet-copy samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-native-code-audit/apng-packets.json.gz) time the entire CLI, including process launch and I/O, for 40 randomized pairs per command after five warm-ups. The original and new outputs were byte-identical on all three inputs.

| Input | Output bytes | M5 after/before |
| --- | ---: | ---: |
| clock.png | 23,680 | 0.979 |
| alogo.png | 16,740 | 1.026 |
| o_sample.png | 38,750 | 0.991 |

## Reproduction

Use the [benchmark CLI](../../README.md) to prepare both revisions, check all four arms, then run the built products with the flags above. The [compressed sample file](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-03-native-code-audit/samples.json.gz) contains per-block samples, seeds, host and compiler metadata, intervals, held-out placements, raw port timings and cold export timings. The two port arrays store sample number, before nanoseconds, after nanoseconds and checksum.
