# Fallible boolean vector queries

contains distinguishes Found/Missing/ReadRefused as Ok(true)/Ok(false)/Err(0).
is_empty preserves len refusal and otherwise compares the length with zero.
Existing selected contracts and get mapping stay stable; the public inventory
intentionally gains these two Source-only functions.

The normal matrix adds query crosschecks to the original search actor before
identical final result/free tuples. [REUSE.json](REUSE.json) fixes eight reused
histories, zero new normal histories. [INPUTS.json](INPUTS.json) pins actual
production and both frozen vendors. Existing Reference and c759 observer remain.

The [controlled refusal supplement](refusal/README.md) separately specifies four
new normal/refusal scenarios and eight actual Reference observations across
both modes. It uses real checked Core; no native query-refusal coverage follows.
[Qualification](QUALIFIED.md) separates those cohorts and records actual exits.
No compiler/Core/lowerer/ABI change or general performance/lifetime claim follows.
