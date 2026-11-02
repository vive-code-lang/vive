# Owning heap iteration and linked-list clearing

These two Linux studies run the original Clang 18.1.3 and Rust 1.88.0 clients under Callgrind. The heap client constructs a binary heap, inserts owning two-word payloads, clones and advances shared iterators, observes the selected value and remaining length, then destroys the heap. Its independent Rust pointer oracle runs outside the mark. The list client first constructs its owner and hole history, then marks only `clear`. It checks the subsequent reuse and folded result after stopping the counter.

```sh
./benchmarks/bench study stdlib-heap-iterator-lifecycle-instructions
./benchmarks/bench study stdlib-linked-list-clear-instructions
./benchmarks/bench study stdlib-heap-iterator-lifecycle-instructions -- --profile original --artifacts /tmp/heap-marks
./benchmarks/bench study stdlib-linked-list-clear-instructions -- --profile original --artifacts /tmp/list-marks
```

The defaults each run four marked processes. The heap default uses the 127-element mixed-direction case under both historical source and compiler combinations. Each returns `9223372036863033377` and uses 62,471 Vive or 60,454 Rust instructions. The list default uses 255 owning elements with holes. Its selected and opened-arena treatments return `12127676679289447814` using 37,355 and 37,101 Vive instructions respectively. Rust uses 60,047 in both builds.

The full heap schedule runs eight geometries with both languages under `08bf8fe4`/`50c0fc9e` and `58d98b57`/`600bb3a3`. The full list schedule runs eight histories with both languages under four source stages. The two stages transferred onto the Rust-binding and resource source unions retain the selected implementation. `panels.json` records the complete source and issuer revisions. `open-list.patch` restores the original single-file private treatment on its public parent. The two preparation patches allow the original profile operators to stop after linking, so the default can execute the selected marks directly.

Use `--history-only` to join the original argv, events and totals in `original-traces.json.gz` to the 48 returned-value and instruction rows in `original.json.gz`. The fresh Linux qualification reproduced all 32 heap and 64 list instruction counts and all returned values. `qualification-linux.json.gz` preserves the fresh counts and the direct comparisons of original and reissued C, object and program files. The two heap source combinations agree throughout this panel. On the 255-element list history, opening the arena saves 254 instructions in the marked clear.

A cold Linux run needs Lean 4.19.0, Clang 18, Rust 1.88.0 and Valgrind. `--cache` sets the source and program cache, and `--issuers` can reuse a cache containing `issuers/<revision>/core`. Use a new `--artifacts` directory to retain each physical Callgrind dump and stdout. `--stage` and `--case` select a particular historical source and input.
