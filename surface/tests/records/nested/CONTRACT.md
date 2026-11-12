# Proposed bounded nested private scalar records

Candidate SX-08/SF-007 composition only; Root has not selected implementation.
A private record field may name another closed private copyable record in the
same module. Leaves remain numeric domains or Bool. Construction uses the
existing positional development convention; projection may select either a
scalar or a record snapshot, and projections compose (`value.item.ready`).

All existing copy semantics recurse through fields: binding/copy/wholeassignment,
projection of a child record and explicit private helper parameters/results
are snapshots. Reassigning a leaf variable, enclosing record or helper parameter
does not mutate earlier values. Nested field assignment remains excluded. Public
interfaces remain scalar wrappers; record types/constructors/helpers stay private.
No outcome/resource/loan/host/generic field or public record ABI is introduced.

Resolve the completely parsed module's record dependency graph before recursive
layout/context closure. Acyclic forward-declared records should have the same
meaning as declaration-ordered records. Direct and mutual cycles reject even in
unused declarations: there is no finite by-value scalar product for either.
A forward-ordered positive prevents an unknown-type failure being mistaken for
cycle checking. Apply existing source/declaration/field budgets and bounded graph
traversal; do not add a permanent two-level nesting limit. Representation details
remain private, with no new heap/ABI/string-based proof claim.

The primary literal has Leaf(value:Count,ready:Bool) inside
Bundle(item:Leaf,bonus:Count). It snapshots the projected child, reassigns the
original leaf/enclosing value, copies Bundle through an explicit helper whose
parameter is reassigned, then returns a Leaf through another private helper.
Its scalar run result is 2*n+1+(flag?1:0), with Count=0..17 and Wide=0..63.
A range failure constructing the original leaf leaves the single output sentinel
unchanged. The existing two-input/one-output record observer is sufficient.

Context closure must recursively include Bundle and Leaf in declaration field
order, Count and any actually used numeric domains, without unrelated records/
domains. JSON serialization must remain finite. Expanded private helpers retain
qualified record dependencies when imported through a public scalar wrapper;
no record type is imported into the caller's source-level namespace.

The small proposal packet includes primary/forward-declaration literals and an
optional two-module scalar-wrapper composition, five manual primary histories
plus explicitly reused forward/module replays. Six negative recipes isolate
wrong nested nominal, direct/mutual unused cycles, nested field mutation, unknown
nested field and excluded outcome-valued field. Proposed codes are S_TYPE for
nominal/cycles/unknown projection and S_UNSUPPORTED for profile exclusions;
Root must adopt them before exact-code testing.

No compiler implementation was read and no compiler/test/build ran. Only JSON
and literal assembly checks are allowed here. Sources/values are independent
source reasoning, not measurements. No new framework, shared edit or commit;
no token, native-proof, performance or broader resource guarantee follows.
