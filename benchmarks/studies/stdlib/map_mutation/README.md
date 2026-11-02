# Mutable HashMap iteration

These studies prepare the original word or owning-key hash map, open its mutable iterator, edit or inspect the requested entries and close the iterator. The client checks every visited key, every changed value, the final map and the result digest. Word and owning inputs use the same public operation. The owning replacement cases also allocate and retire their two-word values.

    ./benchmarks/bench study hash-map-mut-instructions
    ./benchmarks/bench study hash-map-mut-scan-policies
    ./benchmarks/bench study hash-map-mut-resident-controls
    ./benchmarks/bench study hash-map-mut-placement-clock

The counter defaults mark one prepared input. The placement clock runs two pairs on the original 65,536-word map. Linux source builds use Lean 4.19, Clang/Clang++ 18, Rust 1.88 and Valgrind 3.22. Set `VIVE_MAP_MUT_CACHE` to keep prepared sources and binaries. An existing issuer installation can be selected with `--issuer-root` and full-revision directories containing `core/.lake/build/bin/nativeC` and its Lean libraries. The default builder stages the issuer from Git.

## Historical boundaries

| Selector | Full historical selection |
| --- | --- |
| `hash-map-mut-instructions --all` | 64 word/owner inputs, checked, Rust and Clang++, whole call and editing worker. `--policy first` selects the earlier implementation. |
| `hash-map-mut-scan-policies --all` | 14 large inputs across the original first, find, grouped, direct-find, ascending and density scans. `--scan-region both` includes the enclosing call. |
| `hash-map-mut-resident-controls --all` | 14 inputs, two native C slot-handling controls and both regions. The controls use the original checked map layout, search and output validation. One edits in place. The other vacates and restores each occupied bucket. |
| `hash-map-mut-placement-clock --all --blocks 8 --original-calls` | 60 input, comparator and placement cells. Each child constructs fresh maps around the marked operation. `--original-calls` uses the original per-cell call counts. |
| `hash-map-mut-placement-clock --history-only` | Regrades the recorded 1,266 children, 480 admitted pairs and all 60 native ratios and quartiles. |

The first and selected instruction grids each contain 384 observations. The five additional scan implementations contribute 140 distinct observations. Fourteen first-policy whole and worker rows in the scan grid repeat observations from the full first grid. The two native C mechanism controls contribute 56. The Linux qualification reproduced all 964 original counts with both the retained executables and independently source-built programs. All 18 emitted C units matched the originals byte for byte. The 26 freshly linked code sections differed, and all original digests and worker call edges still matched. All 256 resident-control output cases also passed on each product set.

The held public library and selected source are `0e94edc39`. The original issuer is `07792f6db`. The before/after edition uses that same library with `b5df8260c` and `c6014b6e7`, alongside the original Clang++ and Rust clients. This gives 512 frozen-compiler instruction observations. Both issuers and both native controls reproduced their corresponding original counts. The measured calls exclude construction and final validation from the mutation worker. Whole-call counts include them.

Two eight-block source-built seeds and two eight-block frozen-compiler seeds each admitted 480 pairs over all 60 original cells. These bounded runs use one complete fresh map per child. The held-original call-count run admitted 480 of 493 attempted pairs. Its score uses the same sibling-idle rule as the original producer.

## Observed cost

No before/after placement crossed a 5% slowdown in both frozen-compiler seeds. The 65,536-word dense `values_mut` edit took 2.90–2.96 times Rust's marked native time across both placements and seeds. On the dense word input, changing only the native C control from vacating/restoring to editing in place reduced its marked instructions from 4,012,740 to 3,252,150. The checked worker counted 3,724,755, Rust 1,835,014 and Clang++ 1,572,892. The same controlled change reduced dense owning key/value edits from 7,185,599 to 5,088,443. These counts isolate the slot handling cost in the native C control. The remaining checked/Rust difference requires a checked implementation and a matched rerun. [Issue 260 tracks in-place bucket editing](https://github.com/vive-code-lang/vive/issues/260).

[Complete historical and fresh measurements](../../../results/2026-11-02-history/evidence/stdlib/mutable-hash-iterator.json.gz)
