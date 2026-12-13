# Signed scalar count loops

Run the [signed arithmetic tests](../README.md) to replay the [independent histories](CASES.json)
with the [current program](source.vive). The notes below describe the earlier compiler at the cited revisions.

## Earlier qualification

Existing zero-based count loops now compose with signed scalar data and checked
accumulators. Endpoint capture, nominal immutable indices, continue latches and
all intermediate guards remain. Endpoints retain full nonnegative u64 eligibility;
a signed endpoint requires explicit checked conversion. Record/outcome count
graphs remain excluded from this initial signed composition.

[Contract](CONTRACT.md), [eight independent histories](CASES.json),
[three static controls](NEGATIVES.json) and [receiver](check.py). All four were
frozen at `0d4b9c7df` before production. Historical full-word count evidence stays
inherited and is not counted as new execution of huge endpoints.

[Qualification](QUALIFICATION.json) passes at `8c8fa6fc1`: 8 CLI, 16 Reference,
32 pointer and 32 generated-value-header observations across both emitters and
O0/O2. Three Source controls and an admitted accumulator-sign fault are separate.
All 96 expected statuses match; runner/supervisor exit 0, 161 imports unchanged.
Prebuilt Core provenance is unknown. Nine owned ELF outputs retired, recovering
180,224 allocated bytes. [Verified110-member retention](../../../../../docs/research/results/signed-counts-linux.json)
preserves exact captures, observations and inherited controls. Core source/ABI/
defaults stay unchanged; no native loop theorem, timing or whole-agent gain follows.

The maintained receiver pins the standalone C observer and guards the current
Surface compiler, Reference inputs and local Lean native artifacts. A replay of
retained generated C matched all 64 native observations at O0/O2 across both
emitters and rejected the retained accumulator mutation. That check did not
rerun current Surface, Core or Reference; live replay needs a matching Lean build.
