# Nested private copyable records

Independent [Sources and expected behaviors](CASES.json) are frozen before
implementation. Root adopts the [proposed contract](CONTRACT.md): same-module
acyclic record composition, nested snapshots and helper returns; cycles and wrong
nominals reject S_TYPE, excluded outcome fields and field mutation reject
S_UNSUPPORTED. Forward declarations are supported. Existing source/slot budgets
apply without a permanent two-level nesting limit.

Five manual runtime histories and two explicitly reused composition replays use
the existing scalar observer. Compilation/runtime checks are UNRUN at this freeze.
Public record ABI, owner/loan/host/outcome/generic fields and mutable projections
remain outside the slice. No performance/token/native proof claim follows.
