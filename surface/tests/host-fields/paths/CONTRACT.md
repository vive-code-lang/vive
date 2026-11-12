# Checked nested host field paths

**Selected candidate contract; implementation and runtime qualification pending.**
This extends the delivered [one-hop field contract](../CONTRACT.md) under #74.
Tracked as [#349](https://github.com/vive-code-lang/vive/issues/349).
It adds no Core operation, host ABI, numeric default or general Source view type.
Root owns integration; independent Sources and manual observations must be frozen
before compiler feedback. Historical one-hop Sources and expectations stay intact.

## Source form and exact authority

For an incoming `view row:host Row`, use `Count(row.child.value)` when the checked
schema declares `Row.child:host Child` and `Child.value:word`. Use
`row.child.ready` when the leaf is checked Bool. Longer chains repeat the same
rule. The word leaf must remain the immediate operand of an explicit declared
Source numeric-domain conversion; parentheses preserve that relationship.
`value:Count := row.child.value` remains unsupported. Exact Bool stays Bool,
and existing Bool-to-numeric conversion refusal remains unchanged.

Resolve the leftmost name to its actual incoming Binding and exact HostType.
Every intermediate step must name an available host-record field of that exact
nominal schema; the final field must be word or Bool. Equal field shapes, names
or sample values never establish nominal compatibility. Distinguish imported
module aliases/direct calls from local field paths through existing resolution
rules. Existing ordinary copyable Source record projections keep their own rules.

Use only the complete public checked `hostView:true` schema closure supplied by
the selected fresh provider. Preserve its canonical identities, ordered fields,
leaf kinds, transitive definitions and existing API/context fingerprints.
A missing, malformed or private declaration cannot be recovered by source parsing
or a matching Source record. Retained/synthetic schemas remain explicitly
labelled Source fixtures, never fresh checked tool authority.

## Evaluation, callbacks and guards

One evaluated occurrence reads its path root-to-leaf. Distinct occurrences each
evaluate their own complete path, even when they share a prefix. Do not introduce
Source memoization or a getter-purity assumption. Existing left-to-right argument
order, short-circuiting and selected-branch rules apply. Evaluate and guard an
earlier word conversion before any later expression's path callbacks.
A skipped out-of-domain leaf causes no conversion trap. An evaluated invalid
word traps before publishing its result to the caller or changing output sentinels.

Raw host words carry physical word facts, not the target domain's checked range.
Read the leaf, end all intermediate handle uses, then check both target bounds
before publishing the Source scalar. Exact Bool uses a typed Core Bool extraction
followed by Bool-to-word transport, preserving successful false as zero.

Unmapped Rust Host fields are accessor callbacks at the original checked reads;
safe getter purity is not checked. A bounded unprojected Cell trace with stable
returned values is lawful finite native instrumentation. Mapped direct members
retain lawful backend memory-load optimization. Callback traces, logical Core
read sites and physical machine-load counts are different observations. No
volatile/atomic/I/O semantics, invalid memory, invented getter Err edge or
universal getter/native theorem is introduced.

## Temporary lifetime and ordinary failure

Each intermediate has its exact Core host-record type, starts vacant, and is
expression-local. Emit typed `field` operations root-to-leaf. After extracting
the scalar, clear Bool scratch and clear host intermediates in reverse order,
**before** a numeric guard can branch to the common trap. No temporary survives
an expression, loop iteration or branch join. Borrowed backing remains live for
the complete admitted synchronous call; clearing a handle does not destroy it.
Core field projection has no ordinary refusal edge. A failed Source domain guard
remains a modeled trap with unchanged caller outputs.

The original incoming roots remain retained. Existing explicit whole-root helper
forwarding remains; a derived child cannot be forwarded as a host argument,
stored, aliased, returned, constructed, rebound or placed in a record/outcome.
Exclude indexing, strings, slices, mutation, resource mixtures and generic or
escaping views. No owning/loan cleanup policy is inferred from a field path.

## Finite bounds and recursive schemas

Paths consume the existing semantic expression-depth budget, rather than bypass
it through a fused conversion. At resolver-entry depth `d`, charge every field
step, including the scalar leaf: require `d + steps <= 64`, with at most 64 field
steps. Domain-call fusion must account for the child/path depth it would otherwise
skip. Check this finite bound before allocating a path descriptor or typed slots;
refuse exhaustion with `S_LIMIT`. Ordinary surrounding expression limits remain.
This is a conservative development-tool limit, not a new numeric or host type.

Existing token/node, 256-slot and emitted-line budgets also remain; no hard-coded
one-/two-child layout default is added. Follow only the authored finite path.
Do not recursively expand host-record layouts or impose by-value acyclicity:
borrowed schemas may refer back to earlier schemas. Existing visited-set closure
must still validate every required canonical definition. A complete cyclic schema
does not waive path limits; an incomplete cycle grants no authority. Reference
HostInput observations require independently constructible finite logical input;
Source admission of a cyclic schema is not a claim of such a runtime input.

## Typed Core example

These declarations and operations already exist in Core. `Child` and `bool`
scratch begin vacant; word scratch follows ordinary Core word rules. The second
child read is deliberate: the two Source expressions do not share a cached prefix.

```vive
host Row child:Child
host Child value:word ready:bool

proc core_nested in val row:Row result?:word ok = result err =
  locals child:Child raw:word ready:bool bit:word
  field child row Row.child
  field raw child Child.value
  clear child
  le 2 raw else trap
  le raw 17 else trap
  field child row Row.child
  field ready child Child.ready
  bool-word bit ready
  clear ready
  clear child
  add result raw bit
  return ok
trap:
  return err
end
```

For a longer path, use an exact typed intermediate for each host-record step and
clear them in reverse order before the first domain guard. Native projections
carry the same call-scoped API table through child references; generated Rust
accessors tie returned child borrows to the call. Core admission, Reference values,
Rust borrow checking, native FFI/layout, providers and compilers have distinct
trust boundaries. This example is a lowering contract, not a fresh admission run.

## Independent admission and full-flow gates

Freeze nested word/Bool candidate, explicit-accessor and direct-Core Sources with
manual scalar forecasts before implementation. Include asymmetric same-shaped
nominals, success/false, domain endpoints/full-word traps, repeated child callbacks,
first failing guard versus later path reads, skipped invalid branches, loops and
snapshot preservation. Preserve original one-hop and ordinary Source record controls.
Freeze private/unknown fields, wrong intermediate kind, bare words, child escape,
missing closure, complete/incomplete cyclic authority and depth exhaustion refusals.

Then run actual checked Core, logical Reference inputs and safe original-object
native Rust at the selected optimization settings in both lowering strategies.
Qualify callback traces separately through lawful unmapped Host implementations;
Reference scalar values alone do not observe Rust callbacks. Retain first failures
and distinguish input-only schema controls from actual runtime observations.
Whole-agent token, compile-speed, binary-size and performance gains require their
own matched complete-cost evidence. This contract establishes none of those gains.
