# One or two authors on a durable KV change

Does splitting a change across two authors shorten the time to a correct, reviewed program at the same total token budget? The [task](task.md) adds a conditional write to the existing [Vive service](../../../examples/durable-kv/) and its [Rust control](../durable_kv/service.rs). Both must agree on the wire request, index revision, journal bytes, crash recovery and fatal I/O failures. The trial edits disposable copies. See the [two live trials and compiler replays](../../results/2026-12-02-kv-authoring/README.md) for measurements.

## Run

Use Python 3.11+, Clang, Cargo, rustc and `patch` on macOS or Linux. Build the package compiler at the revision being tested. Use a fresh private output directory outside the checkout.

```sh
(cd core && lake build packageCore)
./benchmarks/bench study kv-authoring -- --out /tmp/kv-controls
```

The first command builds the compiler. The second runs offline controls with no provider requests. For a live trial, sign in to the Codex CLI with ChatGPT, choose a model, reasoning effort and aggregate token budget, then run

```sh
./benchmarks/bench study kv-authoring -- --out /tmp/kv-trial \
  --model gpt-6.2-sol --effort medium --tokens 120000 --seed 0
```

This submits the four source files and the task to the model. Authors and reviewers use read-only, ephemeral sessions in empty working directories. The harness builds and executes generated native programs with the caller's permissions. Use an isolated development environment. Raw CLI output can contain local paths and provider metadata. Keep the receipt directory private.

For [saved submissions](../../results/2026-12-02-checked-composition/README.md#saved-inputs), pass `--fixture-revision REV` with `--replay LANGUAGE`. Git and tar restore the original service inputs from that commit in the temporary directory. The compiler, standard library, Rust package split and oracle still come from the current environment. Without that option, replay uses the current service. The report gives the driver and fixture revisions separately.

## What varies

[Preparation](fixture.py) copies the four Vive packages. It splits the maintained single-file Rust server into four local Cargo packages, extracting the map and revision as an index and exposing each package's entry points. Vive's index imports the sealed key type from wire. The Rust index accepts `&str`. The baseline checks exercise this split. Rust uses its standard library and normal release build. Vive uses `./vive build` with the release profile. Each condition starts with original code and a fresh build cache.

| Authors | Initial change | Repair | Review |
| --- | --- | --- | --- |
| One | One author can edit all four packages | One author sees the integrated source and diagnostics | One independent reviewer |
| Two | Parallel authors split wire and service from index and journal | The same repair procedure also receives both handoffs | One independent reviewer |

Both authors see the same starting code. Each returns ordered literal replacements and a handoff. Ambiguous anchors or edits outside the author's files refuse that entire proposal. Other successfully integrated changes survive. The compiler checks the assembled change. An edit error, build failure or failed behavioral check triggers another real submission while budget remains. Each repair starts a fresh context with the current code, the latest handoffs and actual failure. The reviewer sees the first passing candidate and its diff, without the author count, history or grades. Findings are reported separately from behavioral success.

The seed shuffles the four conditions. It does not seed model sampling. This is a public development task with fixed roles, a common edit interface and no tools available to the authors beyond the harness feedback. It measures neither autonomous task decomposition nor the benefit of a language-specific editor. Repeat paired runs with different orders and models before drawing conclusions.

## What counts

- `report.json` records the source revision, host, toolchains, CLI version, model, effort, budget, order, controls and trials. Each trial retains exact prompts, CLI events, submissions, cumulative patches, build and test receipts and final source.
- `first_pass`, `rounds` and `retries` distinguish initial success, the failing stages and actual repair requests. `oracle_pass_seconds` runs from first dispatch to the first passing native check. `wall_seconds` also includes review. `active_seconds` sums CLI elapsed time even when calls overlap. Setup and controls are outside these clocks.
- Each condition gets one scoring budget for all authors, repairs and the reviewer together. Count provider input plus output once. Cached input and reasoning output are subsets. Unavailable fields are null. `review` and `repairs` break out their share of `total`.
- Codex reports usage after a turn. The final turn or parallel pair can overshoot. Charge all of it, stop dispatching when exhausted and exclude an overrun from `accepted`. A passing candidate counts only with a completed review and complete usage within budget. Review findings do not change the oracle score. An incomplete provider turn stops the trial and preserves the available usage. Report failures and overruns alongside successes.

## Independent checks

The [oracle](oracle.py) runs the [existing KV suite](../durable_kv/correctness.py), races four conditional writes to the same revision, kills the server after acknowledgment and checks exact journal bytes. It reopens a log with a torn tail, verifies the surviving row, extends the log, and rejects a checksum-valid record with an impossible expected revision.

The [fsync probe](../durable_kv/sync_probe.c) pauses a commit inside the journal's sync call. During the pause the full record must already be present, the writer must receive no reply and a racing reader must see no new value. Release allows a real sync and acknowledgment. A conflict performs no sync. Injected EIO on the next write must produce a fatal server error. This is a finite ordering check. It does not simulate loss of the kernel page cache or establish power-loss durability.

For each language the baseline runs the existing suite and the reference patch runs both suites. One negative control skips sync on conditional writes. The Vive compiler must reject an attempt to acknowledge a `Written` where the journal requires a `SyncedWrite`. The Rust control builds and the held-sync probe catches the premature reply. A second control in each language builds and acknowledges the write, then fails recovery after the crash. The model never receives the reference patches or test code.
