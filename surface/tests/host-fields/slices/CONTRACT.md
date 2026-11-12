# Checked host slice scalar paths

**Selected candidate contract; implementation and runtime qualification pending.**
This is the next bounded #74 step after [nested host fields](../paths/CONTRACT.md).
It uses existing Core `field`, checked `get` and `len`, without a Core declaration,
native ABI, numeric default or general Source collection/view type change.
Independent Sources, manual forecasts and diagnostic decisions precede compiler
implementation. Root owns integration and full-flow qualification.

## Source forms and exact kinds

For explicit incoming whole read-only roots, select these candidate expressions:

```vive
Count(order.conditions.len)
order.conditions[i].desc
Count(order.conditions[i].rank)
Count(order.conditions[i].fields.len)
```

The checked schemas determine every field, slice element nominal and leaf kind.
A path may contain at most one indexed host-slice operation. Its element must be
a host record, not text, a scalar, a Source record or a structural lookalike.
Record-field chains may precede or follow that index. A terminal `.len` may
observe any checked host-slice, including a slice of strings, without observing
a string element or its bytes. A host record's actual field named `len` remains
an ordinary checked field: `.len` is a length operation only on an actual slice.

Word and length leaves require an immediate explicit declared Source numeric
domain conversion. Bare word/length reads remain unsupported, even in typed
bindings or returns. Exact Bool leaves remain Bool; Bool-to-numeric conversion
continues to refuse. No host child, slice, indexed element or string becomes a
Source value, alias, binding, helper actual, record/outcome field or result.
Retain existing whole-root host helper calls and all-graph profile restrictions.

## Index operands and existing bracket notation

A nonliteral index expression must resolve to a determined existing non-Bool
Source numeric domain. Retain its ordinary argument, arithmetic, conversion and
range checks; neither indexing nor a host schema may infer a numeric default or
an unannotated private input's domain. Refuse Bool as an index and retain an
explicit inference refusal for an undetermined index contract.

Use the existing normal Bytes positional-literal policy for a literal index:
an unsigned integer literal in `0..18446744073709551615` is a contextual physical
position operand. It is not a Source domain, stored/inferred numeric value or
permission to perform full-word arithmetic. Refuse a larger literal with
`S_CONSTANT`, as existing byte positions do. Grouping a literal preserves its
literal status; unary minus and ordinary arithmetic keep their existing rules.
For example, `[0]` is contextual, while `[Count(0)]` is an ordinary explicitly
checked expression and must satisfy Count's actual bounds. A compound expression
such as `[large_literal + 0]` does not inherit the contextual-literal exception.

Preserve existing `input[first..last]` Bytes half-open call-window meaning and
endpoint behavior. A bounded postfix parser may distinguish `[expression]` from
`[first..last]` by the delimiter and continue with following field/index syntax.
Syntax alone grants neither host authority nor general Bytes/Words indexing.
Existing Byte window root/call-local/endpoint restrictions remain unchanged.
This gate adds no slice windows, method calls, implicit inputs or qualified
constructor/pattern lookup.

## Evaluation, guards and partial failure

Evaluate an occurrence from its actual incoming root through the receiver's
field callbacks to the slice first. Then evaluate and snapshot the index once,
including its normal guards/helper effects, then perform the checked `get`.
Continue later fields only after get succeeds. Each separate occurrence evaluates
its entire prefix again; no prefix caching, source memoization or purity fact is
introduced. Preserve left-to-right expression/argument order and short-circuiting.
A skipped invalid index or domain conversion performs neither get nor that trap.

The index expression runs while the receiver prefix's borrowed handles are live.
Any index-expression trap must first clear precisely that live prefix, then take
the prior trap continuation. An out-of-range get leaves its destination vacant:
its refusal edge clears only the live prefix, never the unavailable element.
For this gate, get refusal becomes a modeled Source trap with unchanged caller
output sentinels. It is not an implicit successful fallback, fabricated getter
Err payload, or automatic recovery rule. Earlier callback effects remain visible.
Existing fallible accessor Results retain their separately declared semantics.

On success, extract the word/Bool/length leaf, clear Bool scratch, and clear all
indexed element, slice and host-record temporaries in reverse order **before**
a terminal numeric guard may branch to the prior trap. Both target domain bounds
must pass before publishing the Source scalar. The raw host word/length carries
no checked Source range. Every temporary starts vacant and is expression-local;
none survives a loop iteration, branch join or expression exit. Roots and backing
remain retained for the admitted synchronous call.

## Exact typed Core example

The following existing Core operations illustrate a selected Bool path. A more
complex index expression uses the same `bad_index` cleanup as its local trap
continuation before restoring the surrounding trap. The vacant `selected` slot
is deliberately absent from the get-refusal cleanup.

```vive
host Order conditions:slice.Condition
host Condition desc:bool fields:slice.str rank:word

proc core_desc in val order:Order val i:word result?:word ok = result err =
  locals items:slice.Condition selected:Condition bit:bool at:word
  le i 17 else outer_trap
  field items order Order.conditions
  set at i
  get selected items at else bad_index
  field bit selected Condition.desc
  bool-word result bit
  clear bit
  clear selected
  clear items
  return ok
bad_index:
  clear items
  jump outer_trap
outer_trap:
  return err
end
```

A direct count reads `field items order Order.conditions`, then `len raw items`,
then `clear items`, then both Source Count bounds. An indexed path-length read
adds `field names selected Condition.fields`, `len raw names`, then clears names,
selected and items before its domain guards. Longer record prefixes use their
exact typed slots and reverse cleanup on success and each actual refusal/trap.
This is a lowering contract, not a fresh admission or execution result.

## Authority, limits and trust

Resolve the actual incoming Binding and exact canonical HostType. Every path
step and element kind must come from the complete fresh checked public
`hostView:true` schema closure, preserving existing fields/order/API/context and
provider freshness. Missing/private/malformed/transitively absent schemas and
ordinary nominal lookalikes confer no authority. Retained or synthetic schemas
are separately labelled Source fixtures, not fresh checked tools. Existing
complete cyclic borrowed schemas do not authorize unbounded path expansion.

Path steps and index-expression work consume the existing semantic depth64
budget, including work skipped by fused conversions. Refuse the second index in
a single receiver path rather than silently decomposing it into escaping values.
Retain token/node, 256 generated-slot, emitted-line and call budgets. Validate the
finite typed path before allocating expansion slots. No recursive layout walk,
new numeric type, owning cleanup framework or generic view solver is selected.

Native host slice callbacks supply a valid stable slice/backing for the call;
Core checks index bounds before forming an element reference. Derived references
carry the same call-scoped API/stride, and generated Rust accessors enforce their
borrowed return lifetimes. Providers, C/Rust compilers, native FFI/layout and
observers retain their trust obligations. Safe accessor purity is not checked.
Unmapped Host callback order/count may be observed with a lawful finite stable-
return trace; mapped direct members retain lawful physical-load optimization.
Reference logical values do not observe Rust callbacks or prove native load counts.

Exclude text/string comparison, text indexing/bytes, mutation, resource mixtures,
child/element forwarding, stored/returned intermediates, aliases, host construction,
multiple indices per receiver path and general mutable/escaping loans. No full
ordering port, lifetime/native theorem, token gain or deployment win follows.

## Independent controls before implementation

Freeze candidate, explicit accessor and handwritten direct-Core Sources with
manual expectations for count/path length, empty/last/one-past/maximal index,
exact Bool false, domain bounds/full-word traps, asymmetric same-shaped element
nominals, loop reentry, saved snapshots and selected/skipped paths. Include a
lawful callback trace where a receiver callback precedes an index-helper trap,
and later callbacks do not run after that first failure. Keep callback traces
separate from Reference scalar/output observations.

Freeze Bool/unresolved index, overlarge contextual literal, wrong element kind,
second index, unknown/private field, bare word/length, intermediate escape and
missing schema authority refusals. Preserve original Bytes windows and one-hop/
nested host/ordinary Source record compatibility. Explicitly labelled replays
may reuse earlier host-ordering indexed accessor/domain rows; retain their
ordinary getter error meanings rather than silently reinterpret them as traps.
Run actual Core checking, Reference and safe original-object native Rust in both
lowering strategies. Retain first failures, outputs/sentinels and exact pins;
complete agent/source/provider/runtime costs need their own later measurement.
