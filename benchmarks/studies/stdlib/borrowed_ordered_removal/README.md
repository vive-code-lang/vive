# Borrowed ordered-map removal

This study counts the instructions needed to remove a batch of borrowed word keys from a prepared ordered map. The entry API returns the original resident key and value. The value API returns the resident value. A digest consumes every query outcome and every surviving entry in sorted order. The instruction marks exclude map construction and the final ordered readback.

```sh
./benchmarks/bench study stdlib-borrowed-ordered-removal-guest
./benchmarks/bench study stdlib-borrowed-ordered-removal-guest --original --artifacts /tmp/ordered-removal
./benchmarks/bench study stdlib-borrowed-ordered-removal-guest --case entry-full-mixed --artifacts /tmp/mixed
callgrind_annotate --tree=both /tmp/mixed/profiles/release-vive-entry-full-mixed.callgrind
```

The default selects nine successful entry removals and 257 unsuccessful value removals. The full grid also covers empty maps, 65 residents, all hits, all misses and mixed queries. It measures both historical checked variants against Rust `BTreeMap` and Clang++ `std::map`, then compiles the selected historical library with the frozen before/after Core issuers. Each process reports one complete marked batch.

Use x86-64 Linux with Valgrind, Clang++, Rust and Lean 4.19.0. The source checkout must contain the public revisions in the source record. The original instruction counts used Ubuntu Clang 18.1.3, Rust 1.88.0 and Valgrind 3.22.0. `--prepare-only` builds the six programs. `--cache DIR` selects a separate product cache for another toolchain. `--repo CHECKOUT` supplies the public Git history when running on an execution worker. An existing compiler can be reused with `--issuer historical=/path/to/core`, `--issuer before=/path/to/core` or `--issuer after=/path/to/core`. [Source revisions](source/history.json)

The study restores the transitive Core input from public Git and applies the retained ordered-removal changes. The read-first treatment adds an immutable membership query before deletion. The first and release producers have identical marked tables. All six original exported C units matched a fresh source-based re-emission. The complete source host records contain the linked programs, raw profiles, child output and archived regrade. [Measured results](../../../results/2026-11-02-history/ordered-borrowed-removal.md) [Implementation tracker](https://github.com/vive-code-lang/vive/issues/51)
