# Private records behind scalar module APIs

The [contract](CONTRACT.md) and [literal packet](CASES.json) are frozen before
implementation. Libraries keep their record types, constructors and helpers
private; public scalar wrappers retain the existing native ABI. Two private
`Pair` types with different fields must stay nominally distinct.

Root adopts the proposed privacy/type diagnostics in the contract. Sources and
numeric expectations remain independent of implementation. Eleven earlier
record histories and one collision replay are explicitly reused, not new
independent numeric histories. Compilation and runtime checks are UNRUN at this
input checkpoint. First-failing guard-site qualification remains separate.

Public record transport, owners, nested/generic fields and field mutation remain
outside this slice. No performance, token-efficiency or general proof claim follows.
