# Stable sorting and ordered retention

Five measured library changes share two clients. The sort client places a stable half-open-range sort inside its clock, including temporary allocation and permutation. It exercises tagged words and separately owned values. A complete digest includes the original tags of equal keys and the untouched prefix and suffix. The retain client times a public traversal of an already populated B-tree. The traversal mutates map values, folds removed items and rebuilds node indices when needed. The client drains and checks all survivors after stopping the clock.

| Study | Selected / previous library | Compiler | Original cells |
|---|---|---|---:|
| `stdlib-stable-fastpath-clock` | `a52f631d0` / `94ae0a99d` | `f35ec1b5a` | 96 |
| `stdlib-stable-ties-clock` | `35be66775` / `6771ccce` | `a8b76574d` | 96 |
| `stdlib-stable-merge-clock` | `cd1509694` / `35be66775` | `a8b76574d` | 96 |
| `stdlib-ordered-retain-advance-clock` | `d5035229` / `3a694bb34` | `a8b76574d` | 18 |
| `stdlib-ordered-retain-deferred-clock` | `2390f8431` / `3a694bb34` | `a8b76574d` | 36 |

Each sort series has 16 inputs, two link orders and three independent comparisons. The keep, remove and half-remove retention series use 65,536 resident keys. The advancing-iterator study measures sets, and the deferred-refresh study measures both maps and sets. Each original cell has eight admitted paired observations, balanced across launch order. The retained child data includes calibration runs and rejected attempts.

## Run a comparison

Use x86-64 Linux with Lean 4.19, Clang 18 and Rust 1.88.0 to rebuild the original products. The compiler source recipes apply retained Git diffs to public revisions. The ten workload source graphs retain the original fixture, library files, timing clients, language controls and one-call correctness checks. The default cache is `.research-cache/stable-retain`.

```sh
python3 benchmarks/studies/stdlib/stable_retain/prepare.py \
  --cache .research-cache/stable-retain --family stable-ties \
  --role candidate --role previous
./benchmarks/bench study stdlib-stable-ties-clock
```

The default measures one original input in both executable placements against the previous library, Rust and Clang++. Select any original input with `--input`. Use `--all --original-order` to replay every admitted historical block with its original child batch size. Use `--batch-divisor 32` to shorten the physical replay while preserving all operations, inputs and placements. On a dedicated Linux core, pass `--cpu`, `--sibling` and `--min-cpu-wall 0.98` to apply the original physical admission rules. All measured commands check each complete child digest. The original child CPU/wall observations and paired tables can also be regraded without building any compiler.

```sh
./benchmarks/bench study stdlib-stable-ties-clock -- --regrade-only
./benchmarks/bench study stdlib-ordered-retain-deferred-clock -- \
  --input map-half --cpu 24 --sibling 25 --out /tmp/retain.json
```

For the compiler comparison, prepare `--role before --role after` for the same family, then run `--comparison unification`. This holds the selected historical library and native client fixed. The unified Core input omits its retired explicit storage import. Both exports check the workload, and both language controls retain the original data and allocation policy. The stable-sort library in this experiment predates the current standard library's stable-child API. The current owning-vector API has a separate [marked stable-sort study](../owning_stable_sort/).

The six native `btree-retain-region-*` microbenchmarks take the same keep, remove and alternating predicates down to 1,024 resident keys. They use the current public library, an independently timed region in every arm, both frozen compilers and the original Rust and Clang++ workers. They fit the normal four-arm suite and exclude the enclosing construction and final drain from the reported operation. [Native inputs](../../../cases/stdlib/ordered/std_btree_retain_region/)

## Evidence

`originals.json.gz` contains the original clock configuration, cell summaries, child timestamps, operation durations, process accounting, outcomes and paired schedules. `history.py` recomputes each table using its historical quantile convention and verifies every original digest. The documented totals are 342 cells, 2,736 accepted pairs, 26 rejected pairs and 7,310 child observations. The raw operation clock and the enclosing child CPU/wall fields are separate quantities.

## Xeon qualification

Both original compiler trees were reconstructed and built. The two historical library roles and the pre/post issuers passed 1,824 complete word, owner and tree controls in their original clients. All fourteen emitted C units retained in the original product packets matched their source reissue byte for byte. All forty historical ELF placements had their original executable and text sizes. The full linked files differed. In the twenty checked products, the differences were confined to the process entry and clock helpers. Every named checked worker body matched.

The retained Linux programs and the rebuilt source programs each reran all 342 cells in the original pair orders with bounded child batches. Two separately shuffled pre/post/Clang++/Rust cohorts covered all 342 cells again, and all five normal benchmark commands passed. The completed runs contain 11,064 admitted pairs and 22,128 timed children. The retained-program replay omitted sibling accounting. The rebuilt programs and compiler comparisons ran on Xeon 8573C CPU 24 with its sibling checked before and after each child. [Qualification and per-family evidence](qualification-linux.json)

The historical interventions had different effects. The ordered-word fast path took 0.066–0.075 of the prior time in the two layouts. The tied reverse-run treatment took 0.131–0.139, and the nearly ordered merge treatment took 0.284–0.294. On already populated sets with an all-keep predicate, advancing the retained iterator took 0.593–0.622 of its prior time. The later deferred-refresh comparison took 0.895–0.905 of its separately pinned previous library. These ratios are from the original eight-block tables. [Original observations](originals.json.gz)

None of the 114 pre/post cells exceeded 1.05 in both fresh seeds. Mixed-word sorting in these historical libraries still cost more than twenty times Rust's marked sort. The library returns control to its caller for checked comparisons and applies a separate stable permutation. The original ordered and reverse fast paths avoid much of that work on the inputs they recognize. The current owning-vector stable-sort cost is tracked separately. [Current stable-sort issue](https://github.com/vive-code-lang/vive/issues/97)

The current 1,024-key microbenchmarks isolate a standing ordered-retain cost. On the M5 Max and Xeon 8573C, keeping every map entry took 1.12–1.43 times Clang++ and 2.57–4.65 times Rust. Keeping every set entry took 2.20–3.47 times Rust. Removing every entry or every other entry beat both controls on both hosts. The compiled pre/post worker sections were identical. The marked Xeon instruction counts were 107,152 for a checked keep-all map, 30,483 for Clang++ and 24,650 for Rust. For the keep-all set they were 58,791, 26,387 and 21,578. All six pre/post marked instruction counts matched. The next profile target is the visit and value-update work in a traversal that retains its existing nodes. [Ordered retain issue](https://github.com/vive-code-lang/vive/issues/151)

To collect the native region counters, first prepare the six `btree-retain-region-*` cases, then run `python3 benchmarks/studies/stdlib/stable_retain/marked.py --prepared PREPARED --out OUTPUT` on x86-64 Linux with Valgrind headers and Callgrind. It rebuilds the normal four arms with collection toggled inside the shared timer, verifies their complete outputs, and records one retain interval per role and input. The source-built historical and native timings, the marked counts and the linked-code comparisons are available together. [Raw timing and counter evidence](../../../results/2026-11-02-history/evidence/stdlib/stable-retain/)
