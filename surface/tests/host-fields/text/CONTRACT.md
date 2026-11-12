# Checked host text comparisons

**Selected candidate contract; implementation and runtime qualification pending.**
This is a bounded #74 extension after [host slice scalar paths](../slices/CONTRACT.md).
It uses existing Core host text/get/comparison operations and the existing borrowed
Rust host ABI. Independent Sources, manual forecasts and refusal decisions must be
frozen before implementation. Root owns integration and full-flow qualification.

## Direct comparison only

Admit `==` and `!=` between two exact checked host paths whose final physical kind
is text, for example:

```vive
order.conditions[i].fields[0] == index.fields[i].name
order.conditions[i].fields[0] != index.fields[i].name
```

Each operand permits at most one indexed host-record element and an optional
terminal indexed text element. A direct host text field is also a valid leaf.
A text-element get must select an actual checked slice of strings and terminate
the operand. Exact host-record field chains may surround the host-record get.
The two leaves need not originate in the same host nominal: each path must be
individually valid through its own exact schema. Compare their contents, not
field names, object identities, shared pointers or structural host shapes.

The result is ordinary Source Bool. Text extraction exists only inside this
direct comparison; no public/private Source Text type, signature, string literal,
value, local, alias, helper actual, record/outcome field, return or escape is added.
No text arithmetic, ordering, concatenation, byte/character indexing, length,
normalization or method syntax is selected. Ordinary scalar paths retain their
existing one-host-record-index limit and text-index exclusion. Comparison context
alone enables this separate internal extraction profile; it cannot launder text
through a scalar conversion or stored intermediate.

Keep existing explicit whole read-only incoming roots, at most two per function,
whole-root helper forwarding, distinct-actual rules and all-graph exclusions.
Same-root left/right comparisons are repeated read-only paths, not root copies.
Mutation, resources, generic views, host construction and escaping loans remain
outside the profile. Source records and ordinary numeric/Bool equality preserve
their established behavior.

## Authority and index contracts

Resolve each actual incoming Binding and exact HostType against the complete
fresh checked public `hostView:true` schema closure. Preserve canonical nominal
identities, ordered fields, slice element kinds and transitive definitions in
existing API/context fingerprints. Missing/private/malformed schemas and Source
lookalikes confer no authority. Retained/synthetic metadata remains labelled as
Source-only fixtures, never fresh checked tool authority.

Each index keeps the [existing scalar-path contract](../slices/CONTRACT.md): a
nonliteral must resolve to a determined non-Bool numeric domain; it retains all
ordinary arithmetic/helper/conversion guards. A literal in `0..2^64-1` is only
a contextual unsigned position, not a stored type or new arithmetic default.
An overlarge literal keeps `S_CONSTANT`; unresolved and Bool index contracts
retain their established refusals. Do not infer a domain from position use.

At most one host-record get and one terminal text get are allowed **per operand**.
Do not weaken the scalar-path second-index refusal globally. Retain the existing
semantic expression-depth64 charge, including both operand spines and index
expression work skipped by fused checking; preserve token/node, 256-slot, line
and call budgets. Bound typed shape resolution before allocating expansion slots.
Existing Bytes half-open windows remain terminal in their postfix phase with
unchanged syntax/meaning/refusal behavior. No parser change is expected here.

## Meaning, evaluation and failure

Equality means exact complete UTF-8 byte equality: equal lengths and equal bytes.
There is no Unicode normalization, case folding, locale or null-terminated-string
rule. Empty and embedded-NUL strings remain length-delimited; different encodings
of canonically equivalent text can compare unequal. `!=` is the opposite Bool
result for the same successful comparison. Unequal text is ordinary successful
false for `==`, not a trap, ordinary getter error or recovery path.

Evaluate the complete left operand before beginning the right. Within each path,
read receiver callbacks before evaluating/snapshotting each index, perform checked
get, then continue later callbacks only on success. Every occurrence evaluates
its whole path; no Source prefix cache, memoization or accessor purity assumption
is introduced. Short-circuiting/skipped enclosing expressions retain their meaning.
A left failure performs no right reads. An index-expression/domain trap or get
refusal preserves already performed callback effects and publishes no Bool/caller
output. Existing selected Source traps keep unchanged output sentinels.

Retain the complete initialized left path, including its text handle, while
extracting the right. A right index-expression trap or get refusal must clear
both that retained left path and the initialized right prefix in reverse order,
then take the prior trap. Do not clear the vacant destination of a failed get.
A left failure similarly clears only its initialized prefix. Internal typed
handles do not become Source values or require a new owner cleanup policy.

After both texts exist, select a private scalar decision bit through the existing
Core `str-eq` equal/unequal edges. Join with identical live handles, clear all right
then left handles in reverse order, and only then publish the ordinary Bool.
Invert the decision for `!=`. Both outcomes settle the same handles; the unequal
edge must never be routed through a get-refusal/domain-trap cleanup by analogy.

## Existing typed Core sequencing

This example uses only existing Core types and instructions. Index-expression
traps must use the same live-prefix cleanup as the adjacent failed get; a more
complex scalar index does not change which handles have initialized. The choice
bit is private until the common settlement block publishes result.

```vive
host Order conditions:slice.Condition
host Condition fields:slice.str
host Index fields:slice.IndexField
host IndexField name:str

proc core_names_equal in val order:Order val index:Index val i:word result?:word ok = result err =
  locals conditions:slice.Condition condition:Condition names:slice.str lhs:str fields:slice.IndexField indexed:IndexField rhs:str decision:word
  field conditions order Order.conditions
  le i 17 else bad_condition
  get condition conditions i else bad_condition
  field names condition Condition.fields
  get lhs names 0 else bad_name
  field fields index Index.fields
  le i 17 else bad_index
  get indexed fields i else bad_index
  field rhs indexed IndexField.name
  str-eq lhs rhs -> equal different
equal:
  set decision 1
  jump settle
different:
  set decision 0
settle:
  clear rhs
  clear indexed
  clear fields
  clear lhs
  clear names
  clear condition
  clear conditions
  set result decision
  return ok
bad_index:
  clear fields
  clear lhs
  clear names
  clear condition
  clear conditions
  return err
bad_name:
  clear names
  clear condition
  clear conditions
  return err
bad_condition:
  clear conditions
  return err
end
```

This is the intended lowering sequence, not fresh Core admission evidence.
Native text descriptors/child references carry their call-scoped API/backing;
generated Rust accessors lend valid UTF-8 strings for the complete synchronous
call. Provider stability/lifetimes, native FFI/layout, C/Rust compilers and observers
retain separate trust obligations. Safe accessor purity is not checked. Lawful
finite unmapped Host callback traces are distinct from logical Reference values
and physical machine-load counts; mapped members retain lawful load optimization.

## Checking and independent qualification

Resolve typed path shapes without speculative scalar index checking. Select the
comparison profile only when both operands have exact text leaves; then validate
left/right indices once. Nontext equality follows its existing checker once.
A small separation between schema shape resolution and index validation must not
become cached approval, a guessed field-name type or a new Source Text type.
Missing metadata and mixed text/nontext operands cannot fall through to numeric
comparison by inventing a contract. Rebuild actual facts under existing freshness.

Freeze candidate, explicit-accessor and direct-Core controls before feedback:
==/!=, empty/NUL/Unicode, differing length/prefix, exact byte matches, asymmetric
nominals, left/right OOB, index-helper traps after receiver callbacks, skipped
comparisons and right failure after a completed left. Freeze type/authority,
second host/text index, text extraction/storage/actual, scalar text-index and
normalization/literal exclusions. Preserve existing Bytes and scalar/Bool/record/
one-hop/nested/slice compatibility controls.

Run checked Core/Reference and safe original-object native Rust in both lowering
strategies, retaining first failures, actual pins, output sentinels and separate
callback forecasts. Reuse earlier host-ordering text rows only with explicit replay
labels. This primitive is not a full ordering-parity claim: older Core policies
may prefetch roots/fields in a different callback schedule. Complete source/agent
costs, performance, deployment wins and a native theorem remain separate gates.
