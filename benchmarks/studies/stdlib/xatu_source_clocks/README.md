# Fresh string and word-ring operation clocks

Three Linux studies rebuild the programs behind the original physical clock tables. Each default runs one original input, both link placements and four paired blocks with four operations per child. The programs construct fresh strings or a word ring before starting the operation clock and check the result after stopping it.

| Study | Original operation | Comparison |
|---|---|---|
| `stdlib-utf8-fresh-search-clock` | A late forward or absent reverse two-byte search in 65,536 bytes. Two other jobs split 8,192 bytes on a periodic one-byte delimiter or an overlapping three-byte delimiter. | The original contiguous-byte string, the packed-word string, Rust `str` and Clang++ `std::string_view`. |
| `stdlib-deque-prepared-drain-clock` | Drain a prefix, an interior range near the front, a partly consumed range alternating from both ends, or the whole 65,536-word ring. The interval includes closing the drain and moving survivors. | The checked chunked copy, checked element-by-element buffer, checked owner-backed ring and Rust `VecDeque<u64>`. Clang++ also passed the original functional controls. Its elapsed time was outside this paired table. |
| `stdlib-utf8-buffered-split-clock` | A complete split and its returned scalar over the same two 8,192-byte inputs. | Deferred boundary lengths, the buffered iterator, the earlier fixed split and Rust. |

The string caller compares the scalar and every output byte against Rust, including untouched destination bytes. The drain programs check a checksum over the yielded elements and the complete surviving sequence. Their normal preparation checks all four operations at 7, 4,096 and 65,536 words, with one and three calls, for all five roles and both placements. [Original source roles](profiles.json) · [Original cells and child records](originals.json.gz)

```sh
./benchmarks/bench study stdlib-utf8-fresh-search-clock
./benchmarks/bench study stdlib-deque-prepared-drain-clock -- --all --check-only
./benchmarks/bench study stdlib-utf8-buffered-split-clock -- --all --original-order --cpu 80 --sibling 81 --min-cpu-wall .98 --out /tmp/split.json
```

`--all` includes every operation in the table. `--original-order` selects the original accepted block order and calls per child for search and drain. Buffered split restores the seeded order of the 96 planned blocks and the surviving per-cell batch sizes. Its original worker was replaced before the individual trials and retry order were archived. `--batch-divisor` shortens the archived batches. `--regrade-only` checks the surviving original records without issuing a compiler or measuring a new child.

The 24 search cells contain 700 original child records and 192 admitted pairs out of 274 attempts. The compact record preserves each measured interval, result and admission decision. For old child rows carrying only CPU/wall, the CPU nanoseconds are reconstructed from the recorded wall interval and ratio. The 24 drain cells contain 584 children and 192 admitted pairs out of 268 attempts. Buffered split retained all 12 paired rows, 96 admitted pairs out of 130 attempts, the two complete output frames and their instruction controls. The drain rows came from `samples/paired.tsv` inside the recovery archive. Its sibling `text-samples/paired.tsv` records UTF-8 scan and copy operations. [Original clock records](originals.json.gz)

The historical string subjects issue their original public Core procedures and compile the original Rust clock caller and C++ control. The before/after comparison holds the contiguous search source or the deferred-length split source fixed. The post-unification source spelling omits `import storage`, which became implicit. The separate comparison includes Rust and C++ for both strings. The deque archive retained the three complete emitted C units, the original Rust and C++ implementations and the five marked machine-code regions. Recompiling those units exercises all five original workers. Their source receipts do not provide a before/after Core issuance comparison. [String and ring preparation](prepare.py) · [Linux results](qualification-linux.json)

The first string build needs Lean 4.19.0. Each study needs Clang/Clang++ 18 and Rust 1.88.0 for the original Linux comparison. To reuse a prepared historical compiler, run `prepare.py` with `--compiler REVISION=/path/to/core`, then pass the same `--cache` to the study. A fresh checkout can stage the original public Git sources with `prepare.py FAMILY --stage-only`. The dedicated deque program uses its original emitted units and the public runtime headers. [Build options](prepare.py)

```sh
python3 benchmarks/studies/stdlib/xatu_source_clocks/prepare.py search --cache /tmp/source-clocks --cc /usr/bin/clang --cxx /usr/bin/clang++
python3 benchmarks/studies/stdlib/xatu_source_clocks/run.py search --cache /tmp/source-clocks --comparison unification --all
python3 benchmarks/studies/stdlib/xatu_source_clocks/counter_controls.py split --cache /tmp/source-clocks --output /tmp/split-counters
```

The optional counter control rebuilds the original registered string measurement client and records the complete result plus guest instructions. Run `prepare.py split` before invoking the split counter control. The elapsed studies use `CLOCK_MONOTONIC_RAW`. Whole-child CPU and wall time and the sibling activity check are reported separately from that operation clock. [String counter controls](counter_controls.py)

On the Xeon Platinum 8573C, all 480 historical-schedule pairs were admitted in 484 fresh attempts. In the first link placement the contiguous string took 0.537 times the packed string’s time for the late forward search and 0.583 times its time for the absent reverse search. Two six-block compiler cohorts admitted 432 before/after and native-control pairs with an idle sibling and a minimum child CPU/wall ratio of .98. In the first placement, the deferred-length split took 0.999–1.016 times its pre-unification time. Its post/Rust ratios were 2.164 and 2.188 for the single-byte delimiter, and 1.677 and 1.660 for the overlapping three-byte delimiter. The corresponding single-byte marked counts were 852,165 checked instructions and 893,178 Rust instructions. The standing elapsed gap therefore needs a cycle profile over the repeated delimiter and segment operations. [Linux cohorts and instruction controls](qualification-linux.json) · [Checked delimiter traversal issue #135](https://github.com/vive-code-lang/vive/issues/135)

For the prepared ring's near-front drain, the chunked worker took 0.293 times the elementwise buffer's time, 0.336 times the owner-backed ring's time and 1.002 times Rust's time in the first placement. Its whole and partially consumed drains took 1.125 and 1.133 times Rust's time. All five workers' complete instruction bodies reproduced from their source units. [Word-ring results](qualification-linux.json) · [Unread cleanup and survivor movement issue #103](https://github.com/vive-code-lang/vive/issues/103)

The string instruction control preserves the recorded length of the original program argument, which Rust allocates before the measured strings. Eighteen of the 20 historical counts repeated exactly. The archived and reissued programs agreed on all 12 search controls on this host. The two remaining differences were 24,576 guest instructions in the C++ absent reverse search and 1,152 in its overlapping split. Exclusive Callgrind profiles attributed both differences entirely to glibc's `__memcmp_avx2_movbe`. [Complete instruction observations](qualification-linux.json)
