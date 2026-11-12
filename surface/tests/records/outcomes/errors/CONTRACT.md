# Proposal: copyable record-valued Result errors

Admit Result[S,Fault] when Fault is an existing closed copyable record, for
private helpers and closed public Source contracts in one gate. S retains its
current scalar/record choices. Fault is ordinary data (for example code, offset,
retry), not a new Error keyword, exception or owning obligation. Its leaves
remain numeric/Bool under existing acyclic record rules. No nested outcomes,
outcomes stored in records, owners/loans/host/generic fields or Core transport.

Err(Fault(...)) uses the existing contextual Result constructor contract. Store,
copy, wholeassign, forward, match and pass an explicitly typed error-bearing
Result with snapshot semantics on both arms. Ordinary Err binding yields a
whole fault snapshot, whose fields use existing projections/record bindings.
Mutating the original fault, outcome local or helper parameter cannot alter an
earlier copy. Error payload code0, even an all-zero fault, remains an error.

`?` propagates the **exact canonical fault nominal** unchanged, while the caller
may have a different success type/width. No structural/same-range conversion or
field-name guessing: a same-shaped OtherFault is incompatible. Existing whole-
contract private input inference can use calls, typed locals and explicit returns;
assignment alone supplies no entry facts, preserving reviewed earlier refusals.
Public inputs/results stay explicit. Record-payload scalar pattern binding stays
excluded until its own gate.

Check constructor arguments left to right and evaluate only the selected arm.
An error-record conversion/helper trap is a trap, not an ordinary Err; it leaves
caller outputs unpublished. Preserve inactive-padding initialization and bounded
copy/layout rules when success/error widths differ. Width is tag plus the maximum
checked arm width, subject to existing source/slot limits before expansion—not a
new host layout. The scalar observer cannot directly certify private padding.

Public fault records and all dependent domains/children must have closed public
visibility, including unused helper contracts/direct Checked. Any record on
**either** Result arm makes the public function surface_only and native entry
S_ENTRY for compound input or output. APIs retain Result descriptors plus closed
record/domain tables; context retains canonical string signatures. Selected scalar
APIs omit body-only fault data. Existing scalar-error Result/tag/Err0/native ABI
and private/default schema policies remain unchanged. No native compound carrier
or automatic fault-to-scalar-error translation is introduced.

After Root adoption, freeze a tiny two-module library/scalar-wrapper plan plus
private helper variants. Use a public Fault record and a producer whose record
success is consumed by a different-width success helper through `?`; carry the
same fault through copies and parameter resets. Include one four-leaf success
record versus a three-leaf Fault so propagation also crosses different maximum
carrier widths, not merely different nominal success names.

Manually choose status-sensitive scalar results for success, fault-code0 and trap;
reuse earlier values only where semantics are identical. Controls should isolate
fault snapshot fields, selected/skipped error guards, exact error identity,
public/private visibility, native S_ENTRY on error-only compound signatures,
unchanged scalar-error ABI, and retained Core/nested/owner exclusions. No raw
carrier or universal call-count/native theorem framework is needed.

Adoption inventory from existing CASES: #341 N07-record-error-excluded appends
Result[Count,Pair]; #343 N06-record-error appends Result[Small,Pair]. Both retain
their original S_UNSUPPORTED forecasts/Sources when deliberately promoted to
admission reuse. A public record-error contract additionally needs its own closed
Source-only/native-refusal controls. This is not a new blind reinterpretation.

Proposal only: no Sources/harness/implementation before Root selects. No compiler
reads/research/execution, builds, shared writes or commits; no ABI/default change
or token/performance/native-proof claim.
