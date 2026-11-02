# Shared iterator measurements

Pre-unification `b5df8260c` and post-unification `c6014b6e7` produced byte-identical complete executables on both the Xeon and Apple M5 Max, once with the original iterator library and once with the integrated library. The deque, map and set objects matched individually. The separately compiled runtime object differed, and the linked executables matched. Across all 18 large shapes, the before/after paired medians ranged from 0.957× to 1.042×. [Object comparisons and individual observations](qualification.json.gz)

## Whole-lifecycle baseline comparisons

Each entry spans the two seed medians for sixteen traversals after inserting 65,536 words. The numerator is the complete post-unification typed history. A value below one means Vive took less time than that column's baseline. The original and integrated libraries use the same outer Core procedures, word hash and Rust driver. The four runs supplied 5,184 measured children over twelve balanced blocks per shape, with four complete histories per child and zero parked-sibling busy ticks.

| Layout | Original / Rust | Integrated / Rust | Integrated / Clang C++ | Integrated typed / raw |
| --- | ---: | ---: | ---: | ---: |
| Contiguous deque | 0.772–0.776 | 0.855–0.862 | 0.772–0.781 | 0.613 |
| Wrapped deque | 0.587 | 0.753–0.760 | 0.864–0.867 | 0.653 |
| Dense map | 3.666–3.722 | 1.736–1.755 | 0.408 | 0.634–0.635 |
| Sparse map | 2.626–2.861 | 1.444–1.485 | 1.492–1.540 | 1.101–1.109 |
| Dense set | 1.226–1.244 | 1.101–1.116 | 0.233–0.236 | 1.205–1.223 |
| Sparse set | 0.945–0.950 | 0.933–0.975 | 0.779–0.787 | 1.047–1.078 |

The integrated map retained an advantage over Clang C++ on dense input and took longer than Rust. With eightfold requested capacity and three quarters of the keys erased, it took longer than both controls. The checked dense set took more time than Rust and less than Clang C++. The sparse set and both deque layouts took less time than either control. [Hash baseline investigation](https://github.com/vive-code-lang/vive/issues/127)

## A checked map-cursor comparison

The original map tests one slot at a time. The integrated typed iterator refills a 64-slot occupancy mask, extracts the next occupied lane with `ctz`, and checks its bucket borrow. The integrated raw scan uses `slots.find`. To separate storage layout from cursor choice, the control changes only `map_iter_next` to call the existing checked scanner. It keeps the same integrated map, three-word iterator, length, resident borrows and complete caller. [One-procedure control](map-scan.patch)

For sixteen passes at 65,536 inserted keys, the grouped cursor took 0.624× and 0.625× the checked scanner's elapsed time on the dense map. On the sparse map it took 1.126× and 1.107×. The two sparse 95% paired median intervals were 1.099–1.142 and 1.096–1.123. The two seeds contributed 900 measured children, each with four complete histories and zero parked-sibling busy ticks. The grouped cursor was faster on both Apple M5 Max layouts, including the sparse map that favored the checked scanner on Xeon. [M5 cursor measurements](M5-CURSOR.md) · [Stdlib cursor selection](https://github.com/vive-code-lang/vive/issues/249)

| Additional work per scan at 4,096 inserted keys | Original typed Ir | Integrated grouped Ir | Integrated checked scanner Ir | Grouped / scanner simulated conditional misses |
| --- | ---: | ---: | ---: | ---: |
| Dense map | 118,789 | 212,876 | 112,527 | 129 / 1,859 |
| Sparse map | 536,981 | 147,373 | 103,019 | 895 / 1,154 |

The estimates subtract a complete zero-pass count from a complete sixteen-pass count and divide by sixteen. The grouped cursor did more instruction work on dense input but ran substantially faster. Callgrind's simulated branch misses give one measurable difference between the generated loops. The checked scanner's elapsed advantage on the sparse geometry covers the whole cursor, including every advance. The separately retained bounded-tail investigation targets the final occupancy word. [Tail-scan investigation](https://github.com/vive-code-lang/vive/issues/61)

For the integrated dense set, the typed and raw cursors added 94,211 and 61,445 guest instructions per 4,096-key pass. The equivalent source control caches the reported length and decrements it once after each successful advance. It produced the same complete set object and the same marked counts as the original typed caller. This rules out repeated calls to the length accessor as the cause of the measured set gap. [Length-projection control](set-length.patch)

## Repetition count and fresh processes

An early bounded calibration assigned two repeats to the pre-unification sparse-set setup and three to post-unification. It produced apparent ratios of 0.796× and 0.790× with byte-identical programs. The single-executable intervention repeated the same zero-pass history at one, two, three, four and eight repetitions over fifteen balanced blocks. The medians were 6.190 ms per lifecycle at two and 4.875 ms at three. Minor page faults rose from 4,561 in a single-history child to 9,904 at three and 9,906 at eight. Longer resident intervals amortized the cold work.

The bounded receiver now uses one repeat count per shape across all arms. The qualified four-repeat original-library sparse-set ratios were 0.999× and 0.979×. The original developer schedule keeps its recorded repetition counts.

## Historical source replay

A clean public-only Git store reconstructed all 12 original program and runtime-header inputs, 137 historical compiler inputs and 11 integrated-library inputs. A cold public-source issuer build emitted the exact three C translation units in the original build transcript (12,539, 18,055 and 15,603 bytes). Its GCC 13 objects matched the original-source reissue (3,352, 3,512 and 4,296 bytes). The retained arithmetic oracle independently regraded all 162 old build checks, 1,782 original pilot/measured observations and 180 confirmation observations. [Source roles](sources.json) · [Retained observations](original.json.gz)

The new historical replay completed all 1,458 original measured children and 324 pilots, followed by 162 measured confirmations and 18 confirmation pilots. The 957 initially contended children were handled by repeating 422 complete matched groups. The first pass used Xeon CPUs 60/61 and the repeats used 68/69 on the same socket and NUMA node. Repeated groups kept the original within-group order and repetitions. Every accepted child recorded zero parked-sibling busy ticks. The fresh confirmation intervals spanned 267–361 ms. The table uses the confirmation medians for the original confirmation cells.

| Fresh historical 65,536-word layout | Typed/raw, one | Typed/Rust, one | Typed/raw, sixteen | Typed/Rust, sixteen |
| --- | ---: | ---: | ---: | ---: |
| Contiguous deque | 1.181 | 1.101 | 1.336 | 1.135 |
| Wrapped deque | 0.431 | 0.793 | 0.291 | 0.717 |
| Dense map | 1.023 | 2.186 | 1.050 | 4.390 |
| Sparse map | 1.176 | 1.451 | 1.268 | 5.198 |
| Dense set | 0.999 | 1.421 | 0.947 | 1.762 |
| Sparse set | 1.028 | 1.010 | 1.219 | 0.627 |

The warm default durations were historical 0.12 s, frozen 0.48 s, integrated 0.47 s, cursor 0.17 s. The two frozen libraries passed 324 complete one-call outputs each on Linux and macOS. The single-procedure map control passed 90 on each host. The Xeon instruction probes retained the 18 bounded historical-issuer profiles, all 108 original-library and 108 integrated-library profiles at 4,096 keys, 72 integrated profiles at 65,536 keys and 20 controlled map profiles. The M5 checks used Apple Clang 21 and Rust 1.96 and report functional results and binary identity. [Machine-readable qualification](qualification.json.gz)
