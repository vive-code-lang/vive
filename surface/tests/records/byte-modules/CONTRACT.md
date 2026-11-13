# Copyable record values across a byte-library graph

This is a prospective admission contract, frozen before #398 production edits.
An ordinary entry-rooted Source module graph may combine existing explicit Bytes
roots with copyable records. The graph must contain actual Source bodies only;
all modules, declarations and public type closure remain checked. Existing
module/depth, record-leaf/cycle/layout, slot and call budgets apply. Type-only
record/domain modules and value-only record helpers need no artificial byte API.
No module search, Core operation, carrier or native ABI is added.

The five modules are the entry root, capture helpers, value-only policy, defining
types and exact vendored std.le. Root and capture both reach policy/types, so
canonical defining-module identity must survive shared imports. Header, Frame
and Small are all declared in types.vive; Frame nests that same module's Header.
This fixture grants no cross-module nested-record layout. Public fields use
public defining-module domains/records or Bool, including Tiny in Small. An
identically shaped record or domain from another module remains incompatible
without an existing explicit conversion; private names remain inaccessible.

Capture returns Header value snapshots. A later byte write cannot alter the
snapshot, and assignment to policy.rewrite's record parameter cannot alter the
caller's Header. The policy module contains no byte capability: the root performs
the original argument-case byte write after the value-only rewrite. Capture's
small helper narrows the first byte before reading its second field. Frame and
Small retain their existing scalar/Bool guard semantics. Records never store a
Bytes descriptor, borrow, owner or other resource.

The record-valued inspect path actually calls std.le.read at Width(2). It converts
its nominal Error into types.Byte and its Word into Header's first/second bytes
using explicit nominal conversions, a low-byte mask and an eight-bit shift.
policy.pack retains the original first-byte-times-256 meaning, so the unchanged
manual decode expectations apply. This is library composition, not an implicit
endian cast or an altered numeric oracle. Short input remains ordinary Err(0),
distinct from a trap. Later traps preserve preceding writes and publish no output;
no rollback is introduced. Constructor first-failing-field order is not proved.

CASES.json reuses the entire original 24-row normal array from the pinned
standalone record/Bytes packet unchanged as JSON values: IDs, entry names, bytes,
scalar inputs, outputs and final bytes all remain exact. The eight scalar entry
names and shapes are unchanged. These are reused expectations for a new module
route, not new numerical/effect holdouts. No runtime or component qualification
is part of this freeze. Future qualification should use both ordinary export
modes, real Core admission/Reference/native consumers, full byte effects,
canaries and trap-output sentinels without increasing independent history counts.

Prospective authority and refusal policy:

- Check complete original and reconstructed Linked module/record inventories,
  rooted reachability, aliases, canonical nominal types and private visibility;
  cached approval flags or omitted declarations grant no admission.
- Intentionally admit the valid unused private scalar-leaf types.Spare record.
  It remains in the complete defining-module inventory while absent from public
  APIs. Unused invalid records still fail ordinary field/type/cycle/layout checks.
  This is deliberate Source admission, not a new runtime history or a public type.
- Keep all public record parameters/results, including capture, frame, small,
  inspect, leak and pack/rewrite helpers, Source-only. Their record-bearing native
  entry signatures remain S_ENTRY; scalar root wrappers keep their existing ABI.
- Refuse Core prototypes/targets, forwarding and operation units in this profile,
  including unused declarations. Provider/forwarding profiles keep separate rules.
- Refuse descriptor/view, owner/resource, host and Words record fields or carrier
  mixtures; readonly byte formals never gain edit capability. No stored/escaping
  view, generic record, resource finalization or cross-module nested layout grant.

The existing compiler's actual root check must remain an old S_VIEW refusal at
freeze time. Parser success alone establishes syntax, not whole-graph admission
or execution. Keep these boundaries separate from future native refinement,
application integration, performance/deployment and whole-agent cost gates.
