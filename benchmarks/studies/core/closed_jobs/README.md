# Checking progress of a finite group of workers

Run the Core design experiment with its original native Lean 4.19.0 checkers.

```sh
./benchmarks/bench study core-design-closed-jobs
./benchmarks/bench study core-design-closed-jobs -- --cell race/0 --method cached --blocks 1
./benchmarks/bench study core-design-closed-jobs -- --profile original --output /tmp/closed-jobs.json
```

The default covers a two-worker handoff with two idle workers, relays with competing or distinct receivers, a two-stage chain and a one-worker pool. It uses the original six-way method order and all three resource identities. The older reference program contributes 18 observations and the three-method program contributes 90. Each result includes the decision, the nanoseconds spent checking it, the protocol's size and the counts of reachable and terminal schedules.

The reference method enumerates physical schedules. The reduced method skips idle exits, and the cached method also snapshots the contents of referenced mailboxes before exploring the next resource operation. The executable times the call to `closedAt`, `ClosedJobs.check` or `checkCached` with Lean's monotonic clock. It walks the schedule tree again outside the clock to count completed, stranded, failed and exhausted executions. The original independent Python scheduler grades the recorded work counts, and the receiver compares each new row with its original schedule. All measured methods must agree on acceptance for each shape, size and resource identity. The experiment also checks the original finite corpus of 30,783 templates. The Core compiler and the source-level resource methods have separate performance studies.

The original records contain 72 early reference clocks, 732 later method clocks and nine six-second decision attempts. Three attempts finished and six reached their limit. Use `--profile bounded` to repeat those nine attempts or `--history-only` to grade the retained data without compiling. A timeout has its actual outcome and limit, with no invented checker duration. The original profile preserves each row's arm, order, resource identity and size. Its largest reference schedules take much longer than the default.

On the first run, the receiver stages the two public source revisions and compiles their five and seven Lean modules using the original producer's module order, `leanc -O3 -DNDEBUG` object flags and native link. Later runs reuse those executables. Use `--lean /path/to/lean-4.19.0/bin/lean` to select a toolchain, `--cache DIR` to place builds elsewhere, or `--prepare-only` to separate setup from timing. A shallow Vive checkout fetches either missing source pin from its origin.

The native inputs at the two measured revisions, `af48c015e` and `3bf186376`, are also published at `68f0f8af3` and `6853363f7`. The latter includes the retained timing tables, template census, equivalence proofs and independent schedule oracle. [Original source and results](../../../../core/design/protocol-obligations/closed-jobs/RESULTS.md)
