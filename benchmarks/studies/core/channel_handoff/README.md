# Complete receiver handoffs

Run `./benchmarks/bench study runtime-handoff -- --core /path/to/core --handoff-cohort every` on Linux with two eligible physical cores. The default five-arm selection uses 50 children. Selecting all three cohorts runs 90 children, with 16 scored calls and 12 excluded warmups in each. Add `--full-handoff` to restore the original 384 language-only, 192 same-provider and 1,200 five-arm children with 128 scored calls each. `--out DIR` preserves each seed, order, word digest, batch clock, context-switch count and paired ratio.

Each Vive call opens two capacity-one channels, runs the sender and receiver on the caller and a real pthread, delegates a live data receiver, moves a heap-backed word, checks the returned word, closes the endpoints and joins. Handwritten C calls the same provider. Rust uses synchronous channels and C++ uses futures. The empty pthread arm measures thread creation and joining. Compare Vive with C within a block to isolate the language-generated path under the same provider. The two-CPU placement allows either participant on either core.

`./benchmarks/bench study runtime-handoff-size` builds the four standalone programs under both speed and size profiles with static and system linkage. It records file bytes, text bytes and dynamic dependencies separately.

For a matched scheduling control, add `--swap-handoff-branches --handoff-cohort provider`. This exchanges the checked sender and receiver operands while preserving the same word, endpoints, failure continuations, provider and thread lifecycle. Compare its one-core switch counts and paired wall times with the original operand order under the same issuer.
