# Bounded mutable and readonly byte library reuse

Candidate frozen before implementation. Extend the current
bounded byte-module machinery to qualified mutable and readonly calls. No new
syntax, Core operation, host ABI, public view value or numeric default.

## Selected graph and contracts

This new gate applies only to graphs with an actual lexical builtin edit Bytes
formal. Pure-readonly module graphs and their existing static-forwarding gate
retain their current admission; do not widen or narrow those paths incidentally.

Admit exactly two normal Source modules: a client with one import of an
import-free byte library. Both modules must have an actual public defined
function accepting an incoming lexical builtin Bytes root. A scalar-only client
with an unused byte import, or byte client importing only a scalar library,
does not qualify. Do not hardcode module or function names.

Each byte function has at most one explicit incoming root. Public wrappers may
use edit Bytes or view Bytes; retain exact modes and canonical parameter/result
identities. A library can expose readonly operations to a mutable caller through
the already checked one-call reborrow. Readonly-to-edit remains refused. Keep
existing windows relative to their immediate parent and retain the established
checked helper frames and physical bytes adapters for every downgrade, including
bare roots and nullary Err. Do not substitute a mutable slot into a readonly body.

The client uses ordinary explicit wrapper bodies. Static forwarding is deferred
for this gate, including unused declarations; existing forwarding code does not
grant mutable modes. No function values, closure capture or descriptor storage,
rebind, return, escape or implicit second root is admitted. Resources, records,
host objects, Words, projection groups, operation units, extra/transitive imports
and imported owning APIs remain excluded across the complete graph.

## Declaration and provider authority

Validate all original parsed modules, including unused declarations, then
reconstruct Linked groups against the complete current declaration tables and
module partitions. This MUST work when no function contains a count loop; do not
require an unused loop to trigger authority checking. Missing/stale/partial
partitions, invalid alias/public membership and excluded members cannot acquire
admission from a cached approval boolean. Preserve the existing arbitrary-object
provenance limit: metadata cannot authenticate omitted invented source text.

Builtin Bytes is determined lexically in its defining module. An ordinary domain
named Bytes stays an ordinary canonical domain. Public scalar domains, named
outcomes and errors keep their library identities; same-shaped client types do
not unify implicitly. Existing visibility/public type closure rules apply.

The import-free library owns the selected private binding declarations, using
the same explicit checked provider. ModuleLibrary needs an exact delegate for
bind_mutable_byte_outcome, mapping the canonical Source name through the current
private binding map. Require actual mutbytes or bytes carrier and both-exit
retention as already selected; no new experimental approval flag. This does not
make a public Core procedure secret or create a general new Core access policy.
Private Source prototypes/helpers/types remain inaccessible through the import.

Readonly provider prototypes still use their existing named scalar outcomes;
this gate does not newly admit readonly Result prototypes. Builtin Result keeps
Ok0/Err1; named sums keep declaration-order tags. Ordinary Err, trap publication,
visible prior writes and source numeric guards retain their existing semantics.

## Independent freeze and qualification

Before code, freeze client/library/provider sources, selected APIs/context roles,
private visibility, same-shaped nominal mismatch, raw profiles, forbidden unused
graph members and dirty/missing original/Linked partition controls. Preserve
standalone, scalar-only, readonly-module and forwarding gates at their own scope.

Explicit reuse of the current twelve reborrow effect rows and native empty
controls is appropriate, with provenance; they are not new independent histories.
Run actual Core/Reference/native client wrappers through the same exact provider,
then qualify dependency edits/stale revisions separately. Keep complete library,
provider, adapters and retrieval costs in any later authoring comparison. No
savings, performance, deployment, general borrowing or whole-agent2x claim follows.
