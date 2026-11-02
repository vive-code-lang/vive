# Wrapped deque lifecycle clocks

Six historical schedules timed complete checked and Rust `VecDeque` operations. The C driver repeats the original exported entry, folds its results and reports elapsed nanoseconds inside the child. Each program uses one Linux CPU. The sampler calibrates every arm, records offered and rejected blocks, and admits a complete block only when every child has zero busy ticks on the sibling and at least 98% CPU time relative to wall time. The caller checks the full folded output for every child. Separate driver-first and kernel-first links retain the original code-placement control.

| Selector | Original controls | Cases | Pilots | Accepted/offered groups | Physical children |
| --- | --- | ---: | ---: | ---: | ---: |
| `stdlib-deque-transfer-clock` | Checked `579e8e8f` and Rust | 80 | 320 | 640/807 | 1,934 |
| `stdlib-deque-masked-chunks-clock` | Masked `579e8e8f`, contiguous `d0a48657` and Rust | 80 | 480 | 480/661 | 2,463 |
| `stdlib-deque-legacy-growth-clock` | Public `b7e2a5b7`, updated `579e8e8f` and Rust on the earlier wrap callers | 32 | 192 | 192/323 | 1,161 |
| `stdlib-deque-split-reserve-clock` | Public `b69b669d`, separate reserve path `859f0573` and Rust | 80 | 480 | 480/662 | 2,466 |
| `stdlib-deque-growth-existing-clock` | Preserve, full, spare and Rust on the earlier wrap callers | 32 | 256 | 256/403 | 1,868 |
| `stdlib-deque-growth-transfer-clock` | Preserve, full, spare and Rust on the transfer callers | 80 | 640 | 640/1,003 | 4,652 |

The first selector’s default uses 4,096 words, an append that grows the receiver, and the driver-first layout. Its two arms run all eight original balanced orders at a shorter 35 ms calibration target. The three-arm defaults retain one original 4,096-word input in both placements. Their selections cover asymmetric append for masked/chunks, growth of an existing wrap for public/updated, and explicit reserve for public/split-path. `--profile original` runs the full source-recorded grid at its original 175 ms target. Use `--history-only` for the original tape regrade.

```sh
./benchmarks/bench study stdlib-deque-transfer-clock
./benchmarks/bench study stdlib-deque-masked-chunks-clock -- --history-only
./benchmarks/bench study stdlib-deque-legacy-growth-clock -- --cpu 4 --artifacts /tmp/deque-old-wrap
./benchmarks/bench study stdlib-deque-split-reserve-clock -- --cpu 4 --profile original --artifacts /tmp/deque-reserve
```

The four-arm growth selectors also expose their original source interventions, frozen before/after compilers, standard C++ comparison and separate code-placement experiment. [Four-arm growth controls](GROWTH.md)

The ten transfer modes include one- and two-deque build/drain controls, append with spare receiver room or growth, asymmetric append, split at three positions, explicit reserve and growing from an empty backing. Word and owning-payload clients use 4,096 or 65,536 elements. The older `wrap_words` and `wrap_owners` callers rotate a single deque by one of four offsets, grow it once and drain from alternating ends. Their separate program and Rust control make the effect of changing existing push workers observable. In the original 4,096-word offset-zero case, the updated source took 2.346× and 1.362× the public source’s elapsed time in the two link placements.

`original-scopes.json` names all six actual source roles, admissions and physical denominators. `original/` preserves the physical sample tapes, block decisions, protocols, paired ratios and two-layout material decisions. Only the original executable path in each child’s argv is reduced to its basename. The ratios and material decisions derive from the accepted groups. The raw inputs, PIDs, outputs, repeat counts, rejected attempts and source-level observer remain independently inspectable.

The cold Linux route needs Lean 4.19.0, Clang 18 and Rust 1.88.0. `--cache` selects a source/product cache and `--issuers` can reuse an existing historical Core build. The checked source roles use public Git files and the exact historical `owned_deque.vive` patches. The compiler runtime, driver, ownership policy and Rust client are named separately. `staged-source-label.patch` changes the build receipt to read the source revision from the restored source tree. `--artifacts` retains the new physical tape and checked report in a fresh directory.
