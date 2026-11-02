# Shared collection iteration

One timed history constructs a word deque, map or set, makes the requested edits, traverses the resident collection zero, one or sixteen times, and destroys it. The clock starts after argument parsing and stops before printing the digest. Every child checks the digest for its actual number of repetitions. The 54 original cells combine three collection families, two layouts, three sizes and three traversal counts.

| Layout | Edits and traversal |
| --- | --- |
| Contiguous deque | Fill the ring, then read from the front. |
| Wrapped deque | Move the first quarter to the back, then alternate the front and back. |
| Dense map or set | Reserve the input size, insert every key, then visit all residents. |
| Sparse map or set | Reserve eight times the input size, insert every key, then erase three quarters before traversal. |

The typed arm borrows the collection's iterator. Raw deque traversal uses indexed access. Raw hash traversal asks the collection for its next occupied slot. Rust uses the original `VecDeque`, `HashMap` and `HashSet` code with the same keys and word hash. The Clang C++ controls use `std::deque`, `std::unordered_map` and `std::unordered_set`. A zero-pass history still constructs, edits and destroys the collection.

| Selector | What it holds fixed |
| --- | --- |
| `shared-iteration-historical-lifecycle` | Original `a99b9dab2` library and `cc1341662` issuer, GCC 13, and the original Rust clock. Its three arms are typed, raw and Rust. |
| `shared-iteration-frozen-lifecycle` | Original library and clock under both unification compilers, with typed and raw traversal for each, plus Rust and Clang C++. |
| `shared-iteration-integrated-lifecycle` | The same six arms and byte-identical outer Core procedures with the later public `b5df8260c` collection library. |
| `shared-iteration-map-cursor-control` | Change only the integrated shared map’s next operation to use its existing checked slot scanner. Compare that cursor with the grouped cursor, raw traversal, Rust and Clang C++. |

## Run a bounded comparison

```sh
./benchmarks/bench study shared-iteration-frozen-lifecycle
./benchmarks/bench study shared-iteration-integrated-lifecycle --family map --layout sparse --full --size 65536 --repetitions 4
./benchmarks/bench study shared-iteration-integrated-lifecycle --family map --layout sparse --full --size 4096 --instructions --cache-sim
```

The default runs all six layouts at 4,096 inserted words and one pass. `--full` selects all 54 original shapes. Use `--family`, `--layout`, `--size` and `--passes` to isolate a cell. `--check-only` executes each selected arm once. `--work DIR` preserves the individual child observations and raw instruction profiles. Bounded elapsed comparisons use the same repeat count for every arm of a shape. `--repetitions` fixes it across runs as well.

Instruction profiles bracket one complete history by function entry and exit. `--cache-sim` adds Callgrind’s simulated cache and branch events. Compare the zero- and sixteen-pass profiles to estimate the additional work per traversal. The individual instructions for setup, deletion and destruction stay in the complete-history count.

The historical host used Lean 4.19, GCC 13.3, Rust 1.88 and an x86-64-v3 target. The frozen controls also use Clang 18. `--stage-only` restores the Git-backed source. `--historical-core`, `--before-core` and `--after-core` accept prepared issuers. `--cache` reuses builds. The original three checked C exports were reissued and compared byte for byte with the developer's build transcript. [Source roles](sources.json)

## Reproduce the developer’s measurements

```sh
./benchmarks/bench study shared-iteration-historical-lifecycle --history
./benchmarks/bench study shared-iteration-historical-lifecycle --schedule original --work /tmp/iterator-original
./benchmarks/bench study shared-iteration-historical-lifecycle --schedule confirmation --work /tmp/iterator-confirmation
```

The two explicit schedules replay each developer-recorded child in its original order, with its actual arm and repeat count. The original experiment included 324 pilots and 1,458 measured children over nine balanced blocks. Six cells contained 103 observations shorter than 180 ms. The developer repeated those six cells with 18 pilots and 162 measured children. Four of the twelve displayed one- or sixteen-pass cells use those longer observations. The other two confirmations measured zero passes.

| Original 65,536-word layout | Typed/raw, one pass | Typed/Rust, one pass | Typed/raw, sixteen passes | Typed/Rust, sixteen passes |
| --- | ---: | ---: | ---: | ---: |
| Contiguous deque | 1.164 | 1.079 | 1.313 | 1.116 |
| Wrapped deque | 0.433 | 0.782 | 0.290 | 0.716 |
| Dense map | 1.022 | 2.200 | 1.053 | 4.422 |
| Sparse map | 1.188 | 1.501 | 1.221 | 5.039 |
| Dense set | 1.010 | 1.384 | 0.988 | 1.655 |
| Sparse set | 1.030 | 1.003 | 1.224 | 0.617 |

The original controller’s independent arithmetic model regraded every retained build, pilot and timed digest. The four existing `hash-slot-{map,set}-checked-{dense,sparse}-16-pass` cases remain the smaller native representatives. The whole-lifecycle receivers also cover the original 65,536-entry input, both deque layouts and the raw cursors. [Original numerical records](original.json.gz) · [Fresh measurements and diagnosis](RESULTS.md) · [Machine-readable qualification](qualification.json.gz)
