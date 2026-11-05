# Reusing setup for a bounded export group

**The internal five-export experiment reduces summed compiler-command time by
24.6–28.1%, with unchanged generated C and artifact sizes.** It checks one source
file once, then uses a fresh emitter for each selected entry. There is no
persistent cache, daemon, new syntax or normal byte admission.

## First preserve behavior

Receiver `bf8bcb81`, Core tools `0a7cc588`, compares the five original clients
(`header`, `via`, `window`, `ignore`, `repeated`) in all six storage/call forms.
All **30** grouped clients preserve the separate-process replies, API
fingerprints, maps and Core; only import anchors are rebased for the earlier
artifacts. Actual Core admits all 30, and every C export is byte-identical to
the earlier qualified client. Selected original header observers newly execute
**78,858** native cases at O0/O2/fatal ASan/UBSan. The earlier broader Reference,
window and host-publication evidence retains its original pins.

Actual invalid-last-entry and existing-output commands refuse with bounded
diagnostics. The three focused source/publication groups also cover duplicate,
empty, oversized and malformed selections, bad source/provider metadata, a late
I/O error and existing empty directories/symlinks. Each request permits one to
eight explicit distinct entries; all source products are planned before output
reservation. The manifest marks a completed group. A crash can leave an
incomplete directory; absence of its completed manifest is not success.

## Then count the complete commands

Receiver `2807319b` uses the same tools and original source. Both treatments
perform **one fresh provider query per group**, five Core admissions, five C
exports, five O2 object compilations and five shared-library links. The separate
treatment runs five Python emissions; the grouped treatment runs one. No query
is removed from only one side. Three warm rounds alternate the treatment order;
all **864 commands / 36 groups** are retained.

| Form | Five separate exports | One export group | Less summed command time |
| --- | ---: | ---: | ---: |
| Ordinary / inline | 730 ms | 538 ms | 26.3% |
| Ordinary / shared | 738 ms | 536 ms | 27.4% |
| Temporary / inline | 712 ms | 537 ms | 24.6% |
| Temporary / shared | 729 ms | 542 ms | 25.7% |
| Lazy / inline | 730 ms | 543 ms | 25.7% |
| Lazy / shared | 757 ms | 545 ms | 28.1% |

Values are medians of each treatment's three summed child-command wall times,
including process startup. CPU and peak RSS remain per-command. Group wall time
is retained separately and includes receiver bookkeeping, receipt validation and
file I/O. Core tools are prebuilt; normal CLI dependency refresh, toolchain
installation, cold-cache builds and public module/editor integration are not
measured. Absolute times are local observations, not a universal forecast.

All **180** C exports match qualification, and object/shared-library byte counts
match in each of the **90** paired entry comparisons. This reduces setup work;
it does not shrink generated source, make runtime code faster, reduce single-
export startup, or demonstrate whole-agent token savings. Batch selectors and
request/response costs remain part of the later agent trial.

## Public tooling gate

Prepare an independent public-tool corpus for already admitted scalar profiles
before changing a normal command. Cover different bodies, dependency/module
graphs, malformed final entries, provider declaration/body changes and changes
between query and backend admission. A fresh query per group does not by itself
establish an immutable provider snapshot for all later phases. Reuse the existing
snapshot/dependency machinery, preserve all guards and diagnostics, and refuse
stale or mixed artifacts. Keep destination refusal and crash semantics explicit.
Measure actual complete commands again after a real public integration.

Paired C79 language/host contracts are unchanged: this is an internal tool over
the existing candidate byte profile. The [frozen plan](PLAN.md),
[qualification receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/export-batch-qualification.json)
and [complete cost receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/export-batch-costs.json)
remain separate evidence. Repeated exact stdout is referenced losslessly to the
qualified record; every timing observation remains present.

```sh
.venv/bin/python surface/tests/libraries/borrowed-bytes/av1/batch/check.py \
  --core-tools-built-from 0a7cc588 \
  --qualified-artifacts .local/av1-receiver/surface-qualification \
  --artifacts .local/export-group-replay
.venv/bin/python surface/tests/libraries/borrowed-bytes/av1/batch/costs.py \
  --core-tools-built-from 0a7cc588 \
  --qualified-artifacts .local/export-group-replay \
  --artifacts .local/export-group-cost-replay
```

Use matching Core tools and fresh ignored output directories. Neither runner
promotes a running, failed or timed-out process into a passing observation.
