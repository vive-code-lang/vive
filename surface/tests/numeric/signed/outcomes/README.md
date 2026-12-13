# Signed copyable outcomes

The [producer](source.vive) returns named variants and standard results.
The [consumer](inputs/source.vive) reads only the active payload.
Returning a stored `Err(0)` succeeds.
See the [signed replay](../README.md) for the executable test.

## Earlier qualification

Bounded signed leaves compose with existing Result and named outcomes. Preserve
snapshots, exact-error propagation and nominal payloads. Ordinary Err0 is a
successful Source outcome. Active payload bounds and inactive zero padding are
separate checks; record-bearing outcomes retain their native S_ENTRY boundary.

[Contract](CONTRACT.md), [ten original output/wrapper histories](CASES.json),
[four separate input histories](inputs/CASES.json), [static controls](NEGATIVES.json)
and [receiver](check.py). Both packets were frozen before production, separately
at `95857cf9b` and `aa322e766`; their counts remain distinct.

[Qualification](QUALIFICATION.json) passes at `815b66bf4`: original outputs give
20 Reference/40 pointer/40 value observations; inputs separately give 8/16/16.
Four static actors (five commands) and an admitted payload-sign mutation are
separate. All 132 expected statuses match; runner/supervisor exit 0. All 161
compiled imports remained unchanged; prebuilt Core provenance stays unknown.
Seventeen owned ELF outputs retired, recovering 319,488 allocated bytes.
[Verified110-member retention](../../../../../docs/research/results/signed-outcomes-linux.json)
preserves exact captured inputs and raw observations. Core source/ABI/defaults stay unchanged;
no general signed resource/count profile, native theorem or cost gain follows.

The maintained receiver pins the standalone C observer and guards the current
Surface compiler, Reference and local Lean native artifacts. Retained generated
C reproduced 80 output-cohort and 32 input-cohort observations; the retained
payload-sign mutation exited 1. Live replay still needs a matching Lean build.
