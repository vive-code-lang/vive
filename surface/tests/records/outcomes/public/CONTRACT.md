# Proposal: public Source contracts for record-bearing outcomes

Recommend a small module gate extending the private #341 slice, without a native
record-outcome ABI. Permit closed public `Result[PublicRecord,PublicCode]` helper
contracts and public named sums whose record arm has one sole public record
payload; other arms retain existing nullary/zero-to-three scalar contracts.
Underlying records/domains must be public through ordinary module visibility.
Existing record field/acyclicity/budget rules remain unchanged.

Public helper inputs/results stay explicit. A signature containing a record-
bearing outcome is `surface_only`, whether it occurs on input, output or both.
Native entry refuses S_ENTRY. Ordinary public scalar wrappers, scalar Result
and scalar named-outcome signatures retain their existing ABI/default behavior;
using a private record-bearing outcome in a body does not change those boundaries.
Core prototypes remain excluded S_UNSUPPORTED. This is Source reuse metadata,
not a new raw carrier, host decoder or native export format.

Importers may construct these outcomes under existing explicit/contextual nominal
contracts, store/copy/wholeassign/forward them, pass them to typed public Source
helpers, and use ordinary exhaustive match or `?`. `?` extracts a record snapshot
and propagates the exact scalar error domain—including Err(0)—into a compatible
Result return. Record inputs/results, active-arm records and extracted fields
retain snapshot semantics. A foreign same-shaped record/sum is not the same
nominal; a foreign same-range error domain is not compatible. Constructor lookup
must not guess from spelling or field shape.

Evaluate only the chosen arm/record construction; guards precede complete result
publication. Keep original snapshot, skipped-guard and sentinel controls. Scalar
pattern binding of record payloads remains excluded pending its own gate; existing
record bindings after match/`?` are unchanged. No record errors, nested outcomes,
mixed record-plus-scalar arm, owner/loan/host/generic field or outcome-in-record
extension is implied. Private types, constructors and helpers stay inaccessible.

API Result descriptors preserve the existing structured convention. Named sums
use ordered variant payload nominal names, records use ordered field names/types,
and domains close transitively. Selected record-outcome helpers include those
public dependencies plus `surface_only`; selected scalar APIs omit body-only
record/outcome schemas. Default module API follows the public-sum export policy,
including public record-bearing declarations without changing historical scalar
private-sum/default-domain behavior. Private record-bearing sums retain #341's
private-only/default omission policy. Agent context preserves its separate string
signature convention, canonical qualified dependencies and finite JSON closure.

After Root adoption, freeze one two-module library/importer pair. The library
exports Pair/Code/Reply and explicit make/copy/forward helpers. The scalar caller
constructs/matches imported values and uses a private scalar-Result bridge for
`?`; native public inputs/outputs remain the existing two/one scalar words.
Reuse #341's status-sensitive values (distinct Have/Refused/Empty/Legacy results)
and guard/snapshot cases, labeling module replays as reuse. Add small controls
for private payload/domain exposure (S_VISIBILITY), foreign record/sum/error
nominal mismatch (S_TYPE), native record-outcome helper entries (S_ENTRY), and
unchanged Core/profile exclusions. Public schemas must serialize to JSON.

Compatibility adoption is explicit: original #341 N03/N04 public helper/sum
exclusions retain their frozen S_UNSUPPORTED predictions and Sources. New closed
public versions are now proposed Source-admission positives with source_only
classification/native S_ENTRY, not new blind cases. Private exposure must remain
refused; this does not promote private records/outcomes or legacy host ABI.

Proposal only. No Sources/harness until Root adopts; no compiler implementation
read/research/execution, builds, shared writes or commits. Scalar observers do not
directly inspect private inactive padding or establish a native correctness theorem.
