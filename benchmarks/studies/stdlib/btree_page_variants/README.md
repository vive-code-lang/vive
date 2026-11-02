# B-tree page and recursive word-map profiles

These nine Linux studies run the checked programs and controls used to compare representations of an ordered word map. They reproduce 252 separately executed children. Each child receives its original numeric stdin and must reproduce the complete ordered-map output. The original hosts either bracketed the split or counted the complete construction, split and drop. The replay selects the same interval for each row.

| Study | Original operation and controls | Children |
| --- | --- | ---: |
| `stdlib-btree-dense-nodes` | Dense recursive nodes, whole and split | 14 |
| `stdlib-btree-subtree-cache-branches` | Flat map, packed pages and Rust, with cache and branch simulation | 10 |
| `stdlib-btree-online-page-intervals` | Flat, packed and online pages, plus Rust | 36 |
| `stdlib-btree-adaptive-page-search` | Adaptive and earlier scattered page search | 36 |
| `stdlib-btree-locality-page-search` | Locality candidate and earlier scattered page search | 36 |
| `stdlib-btree-scattered-page-search` | Scattered-search candidate and its predecessor | 36 |
| `stdlib-btree-recursive-boundary` | Recursive boundary candidate, whole and split | 14 |
| `stdlib-btree-recursive-equality` | Recursive equality candidate, whole and split | 14 |
| `stdlib-btree-recursive-online` | Recursive and adaptive page clients, plus Rust | 56 |

The short entry selects the smallest original geometry and includes every arm and page width physically observed for that geometry. Its warmed command took 0.54–1.78 seconds per study on the Xeon Platinum 8573C. Add `--full` to repeat the study's complete set. Sizes reach 65,536 keys, and the page search trials include widths 127 and 256. The earlier source tables sometimes reused previously recorded page or Rust observations. The table above counts each study's physical children.

```sh
./benchmarks/bench study stdlib-btree-subtree-cache-branches
./benchmarks/bench study stdlib-btree-recursive-online -- --full
```

Preparation uses Lean 4.19.0 and the three original Core compilers at `d9cffebdd`, `fc58e3d21` and `53cd8d277`. It compiles the original checked procedure graphs with Clang 18.1.3 for x86-64-v3 and links the original Rust 1.88.0 controls. The source inventory gives the originating Git revision of each actor. It uses public Git blobs when their bytes match and retains the remaining 24 original source files. [Actor sources](actors.json) · [Original inputs, outputs and counters](original.json.gz)

All 252 freshly issued children matched their original guest instruction count and complete output. The 13 surviving generated C units matched byte for byte. The equality candidate's original C and executable were absent from the transferred product. Reissuing its 24,259-byte unit from `f6b618615` reproduced its 14 original observations. Fifteen of 16 surviving linked text sections matched the rebuilt text. The recursive Rust executable's text differed, while all its observed instruction totals and digests agreed. Reopening the surviving original executables separately reproduced all 238 available instruction totals.

The ten subtree children additionally use the original Valgrind 3.22 cache model and branch predictor. Fresh instruction, data-read, data-write and all four branch totals matched in every child. Simulated cache misses differed by up to 11 events, including differences when rerunning the retained executable. Two freshly issued children matched every original event, and one retained-executable rerun matched every original event. Three right-edge traces omit the final two zero branch totals in Callgrind's physical output. The raw records preserve this difference. [Source and product qualification](qualification-linux.json) · [Original, rebuilt and reopened event vectors](observations.json.gz)
