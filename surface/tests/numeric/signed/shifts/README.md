# Checked signed shifts

Run the [signed arithmetic tests](../README.md) to replay the [independent histories](CASES.json)
with the [current program](source.vive). The notes below describe the earlier compiler at the cited revisions.

## Earlier qualification

The data domain selects arithmetic signed right shift or logical unsigned right
shift. Signed left shift checks mathematical overflow before the nominal result
range. Every shift checks its independently typed count is within 0..63, including
zero data and negative signed counts. A later reverse shift cannot erase a trap.

[Contract](CONTRACT.md), [14 independent histories](CASES.json),
[two static refusals](NEGATIVES.json) and [receiver](check.py). Freeze `d15d9f39c`
precedes implementation `479132254`; receiver `63631638e` consumes literal oracles.

[Qualification](QUALIFICATION.json) passes at `540de79c5`: 14 CLI, 28 Reference,
56 pointer and 56 generated-value-header observations across both emitters and
O0/O2. Two Source count refusals and an admitted arithmetic-shift-to-division
fault are separate. The unchanged oracle distinguishes -7 >> 1 = -4 from -7 / 2
= -3. All 133 expected statuses match; runner and supervisor exit 0. All 161
compiled project imports remain unchanged; prebuilt Core provenance is unknown.
Nine owned ELF outputs retired, recovering 196,608 allocated bytes. [Verified 141-member release retention](../../../../../docs/research/results/signed-shifts-linux.json)
preserves exact captured sources and saved checks. No complement, wider counts, C signed ABI, native
theorem, performance, complete deployment or whole-agent gain follows.

The maintained receiver pins the standalone C observer and guards the current
Surface compiler, Reference inputs and local Lean native artifacts. A replay of
retained generated C matched all 112 native observations at O0/O2 across both
emitters and rejected the retained wrong-rounding mutation. That check did not
rerun current Surface, Core or Reference; live replay needs a matching Lean build.
