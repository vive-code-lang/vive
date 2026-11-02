# Adjacent Vec dedup and ordered-tree append

These receivers restore eight operation clocks and six marked instruction comparisons in the original collection experiments. The checked Vec and BTree sources are compiled with their recorded Core issuers. The controls use Rust 1.88, Ubuntu Clang 18.1.3 and libstdc++ on Linux x86-64.

## Marked operations

The Vec studies cover words and two-word owners at 4,096 and 65,536 elements, with distinct, equal, grouped and alternating keys. The mutable projections update each compared resident. An independent model checks the reverse fold over every surviving value. Each program also runs the original empty, singleton, short, full and spare-capacity cases.

| Study | Published operation counts | What the mark encloses |
| --- | ---: | --- |
| `stdlib-vector-readonly-clang-instructions` | 80 | The original read-only projection in checked Vec and Clang++ `std::unique` on 40 word and owner shapes |
| `stdlib-vector-first-duplicate-instructions` | 64 | The first-duplicate scan and alternating branches against the public worker and Clang++ on 16 shapes |
| `stdlib-vector-adjacent-predicate-instructions` | 80 | The checked cursor, direct key and mutable predicate operations, with the two original Rust controls |
| `stdlib-vector-keyed-dedup-instructions` | 48 | The preceding checked cursor, direct key and Rust comparison |
| `stdlib-vector-mutable-predicate-instructions` | 80 | The selected compiler on the later mutable caller |
| `stdlib-btree-append-marked-instructions` | 108 distinct | Map and set append using the public, early-settlement, indexed-queue, threaded-repack, Rust and Clang++ workers |

The earlier five-arm tree table repeats 90 of the six-arm table's values. The earlier compiler on the later mutable Vec caller repeats the first five-way table exactly. The independent BTree model orders the entire destination and applies the original source-wins rule on an equal key. The earlier read-only and first-duplicate experiments have another 144 whole-export controls. The 208 whole-export Vec profiles were collected to read each operation's call edge. The full replay checks that each edge agrees with its isolated operation count.

## Operation clocks

| Study | Cells | Timed operation |
| --- | ---: | --- |
| `stdlib-vector-first-duplicate-clock` | 24 | The first-duplicate and alternating source treatments on eight word shapes across both linked placements, with their original public and Clang++ comparisons |
| `stdlib-vector-clang-unique-production-clock` | 4 | Checked mutable API with a neutral projection versus Clang++ `std::unique` and erase |
| `stdlib-vector-clang-unique-shared-clock` | 4 | Shared read-only projection against the same Clang++ program |
| `stdlib-vector-clang-unique-paired-clock` | 4 | Paired-borrow scan against that Clang++ program |
| `stdlib-vector-dedup-cursor-clock` | 8 | The previous and selected compiler on an unchanged mutable caller, with stock Rust |
| `stdlib-vector-dedup-rust-slp-clock` | 4 | The identical Rust source with LLVM SLP enabled or disabled, plus the checked word operation |
| `stdlib-btree-spine-append-clock` | 48 | Current versus previous, Rust or Clang++ map/set append on eight inputs at two placements |
| `stdlib-btree-threaded-append-clock` | 8 | Four-way public, threaded, Rust and Clang++ append on four inputs at two placements |

The three Clang++ studies compare the complete returned word sequence, the number of callback calls and the backing allocation. Their timer encloses the one dedup operation. The cursor and SLP studies check the complete reverse digest. The tree studies build both ordered collections before the timer, append, then read and settle both results. The 104 original cells retain 4,915 child observations across pilots, rejections and accepted groups. The first-duplicate study alone retains 96 pilots and 765 offered pairs, of which 192 were admitted. The threaded tree series accounts for 768 children in 24 blocks.

Run a registered study through `./benchmarks/bench study ID`. The bounded form uses original inputs and short batches. `--full` restores all marked input sizes or all admitted clock orders and their original batch counts. `--archive` grades the original tables without compiling. The clock accepts a pinned `--cpu`, `--sibling` and `--min-cpu-wall` for the recorded admission protocol. For the five Vec clocks, that protocol required at least 0.98 CPU/wall in the child and its timed operation.

The shared cache defaults to `.research-cache/adjacent-append`. The checked programs require Lean 4.19.0. Set `LAKE`, `CC`, `CXX` and `RUSTC` to the desired toolchain and use a separate `--cache` for each toolchain crossing. Marked runs additionally need Valgrind Callgrind. The source graph package preserves every loaded file, the uncommitted index-queue source and the original marked worker names. The compiler recipes reconstruct private issuers with readable patches from public Git ancestors. The R010 threaded packet retained its original raw clocks and four source roles. Its fresh linked programs are reissued from those sources.

[Original checked sources](source/source-graphs.json.gz) · [Compiler recipes](source/issuer-patches.json.gz) · [Original marked profiles](results/guest-originals.json.gz) · [Original operation clocks](results/clock-originals.json.gz)

## Linux measurements

Both the source-built programs and the recovered programs reproduced 460 operation marks and 352 surrounding caller profiles. Each passed 3,412 complete word, owner or ordered-collection output checks. The eight full source-built clocks admitted 912 groups containing 2,280 children on a Xeon Platinum 8573C. All admitted groups had zero busy ticks on the paired hardware thread. The bounded command passed for all 14 study IDs. The six clock cohorts with separately replayed original executables are identified in the qualification record.

[Original read-only and first-duplicate measurements](results/earlier-originals.json.gz) · [Linux qualification](results/qualification-linux.json) · [Individual fresh observations](results/measurements-linux.json.gz)

The first-duplicate clock also exposes the original Callgrind window on a freshly filled 4,096-resident vector. Run `./benchmarks/bench study stdlib-vector-first-duplicate-clock --fresh-root-instructions` for six bounded marks. Add `--full` for all 24, or `--profile-dir /tmp/dedup-profiles` to keep the raw profiles. The markers are `xatu_unique_words` and `xatu_unique_owners`. The two linked placements, distinct and eight-word-run inputs, two checked treatments and Clang++ unique/erase all retain their own observations.

The two original packets carried the same 24 raw profiles. On the Xeon Platinum 8573C, all 24 fresh source and 24 retained executable counts matched them. Every named operation body was byte-identical across all 12 fresh and original linked programs, and both program sets returned the original 672 independent complete output checks. The distinct word input took 61,453 instructions with the published worker, 26,630 with the alternating scan and 28,673 with Clang++. On eight-word runs, the three counts were 29,200, 29,216 and 30,212. [Original marked observations](results/fresh-root-original.json.gz) · [Linux source and retained qualifications](results/fresh-root-qualification-linux.json)
