# Complete receiver handoffs

Use the receiver handoff study to compare generated Vive code with handwritten C on the same channel provider. The clock starts before channel creation and stops after the worker joins. The empty pthread arm measures the cost of starting and joining a worker by itself.

Each Vive call opens two capacity-one channels, runs the sender and receiver on the caller and a real pthread, delegates a live data receiver, moves a heap-backed word, checks the returned word, closes the endpoints and joins. Handwritten C calls the same provider. Rust uses synchronous channels and C++ uses futures. The two-CPU placement allows either participant on either core.

## Run the handoff clock

From the repository root, use the [runtime driver](../../runtime/run.py) on Linux with a built Core compiler and two eligible physical cores.

```sh
python3 benchmarks/run_study.py benchmarks/studies/runtime/run.py handoff --core core --handoff-cohort every
```

The default five-arm selection runs 20 children in forward and reverse order on both placements. Each child makes four scored handoffs after two excluded warmups. Selecting all three cohorts runs 44 children. Add `--full-handoff` to restore the original 384 language-only, 192 same-provider and 1,200 five-arm children with 128 scored calls and 12 excluded warmups each. `--out DIR` preserves each seed, order, word digest, batch clock, context-switch count and paired ratio.

`python3 benchmarks/run_study.py benchmarks/studies/runtime/run.py handoff-size` builds the four standalone programs under both speed and size profiles with static and system linkage. It records file bytes, text bytes and dynamic dependencies separately.

For a matched scheduling control, add `--swap-handoff-branches --handoff-cohort provider`. This exchanges the checked sender and receiver operands while preserving the same word, endpoints, failure continuations, provider and thread lifecycle. Compare its one-core switch counts and paired wall times with the original operand order under the same issuer.

On a Xeon Platinum 8573C with CPUs 80 and 82 available, the bounded normal command finished in 1.91 and 1.98 s. The 20 children occupied 50 and 53 ms from first launch through last exit. The previous 50-child command took 2.11 s on the same pair, including 166 ms for its children. Export, host compilation, linking and reporting account for the rest. A separate run of that previous default took 42.99 s, including 21.37 s in the scored handoffs. Preserve the placement and context-switch counts when comparing schedules. [Matched default measurements](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-handoff-default.json.gz)
