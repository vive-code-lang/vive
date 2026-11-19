# Resident-backed production vector search

The control is the original production module. The candidate changes only find's
private implementation: borrow an indexed word, copy it inside its lexical arm,
then compare and return after closing the resident and its adapter. Search/find/
get public contracts and the get provider mapping remain unchanged.

[REUSE.json](REUSE.json) fixes eight exact original search case objects and
byte-identical callers, with zero new input histories. [INPUTS.json](INPUTS.json)
separately pins the old production module and installed candidate. The runner
requires the actual production file to match the frozen committed candidate.
Existing Reference and c759 physical observer bytes remain unchanged.

Production find retains while: introducing count here would currently select
whole-graph count restrictions for importers, potentially constraining unrelated
two-owner clients. Per-function profile scoping remains future architecture.
[Qualification](QUALIFIED.md) records actual stages and exact limits, including
the two-owner admission check. No performance or general native proof follows.
