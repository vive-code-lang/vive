# Choosing owning-operation body syntax

Research comparison, not admitted syntax. The independent Core client and the
internal branch plan already have separate runtime qualification. A shorter
spelling must preserve that behavior before it can count as a language feature.

## The work the source must express

The selected operation has two ordinary results. On success, the client observes
and releases returned backing while a separate LateAck stays live. On refusal,
the original Read<Both> returns. The receipt is spent on both paths, and the exact
view stays live. Exchange refusal continues with the original observation word;
this policy must remain explicit. The test driver still supplies receipts and
settles the duty afterward, so this is not a complete Surface lifecycle client.

The observed word comes from Core storage. No declared Surface interval proves
its range. Keeping it in a private checked provider contract is different from
admitting it to ordinary Surface arithmetic or a bounded public numeric API.
A failing conversion while LateAck remains live needs a path accounting for that
duty. It cannot become an ordinary trap merely to reuse today's scalar emitter.

## Three authoring forms to compare

| Form | What the agent writes | What remains to establish |
| --- | --- | --- |
| Explicit products and matching | Local type/product declarations, the call, both branch bindings and complete returned roles | Source groupings must flatten to Core slots without pretending scoped duties are storable; charge repeated declarations |
| Derived boundary and explicit branches | Select the checked provider contract, bind literals, then write both branch bodies and complete return roles | The branches must retain exact dependencies and expose their derived result types without a second handwritten signature |
| Selected result-role transformation | Select one ordinary result and the role to consume/replace; write that bounded transformation | Every unselected role must be forwarded unchanged, and the other ordinary result must be preserved by an explicit rule; omission must never mean disposal |

The third form is a candidate for removing repeated custody plumbing. In this
case its semantic change would be:

```text
success: (exact view, backing, LateAck)
         replace backing with observed word after explicit exchange and release
       → (same exact view, observed word, same LateAck)
refusal: (exact view, Read<Both>) → unchanged
```

This describes a typed transformation, not a final operator or parser grammar.
The first experiment can be closed and monomorphic: infer the complete remaining
roles from one actual provider query, rather than introduce general polymorphic
rows, stored closures or a new runtime representation. That is a design hypothesis
to check against the explicit branch control, not a soundness result.

## Conditions for preserving the other roles

The transformed role must be live on the selected result. The body may consume
it only through admitted operations, and must produce its declared replacement.
An unselected obligation cannot be captured, dropped, renamed into a different
identity or reconstructed from its representation. The exact retained root stays
protected. The first profile should reject transformations requiring a larger
dependency scope rather than guess that their captures are independent.

Private agent context must display the complete before/after contracts, including
untouched roles and the preserved refusal. A short source fragment is not license
to hide those facts in tool responses. Source maps must attribute any generated
identity forwarding and branch checks to the declaration that requested them.
Ordinary Core admission remains mandatory for the whole generated graph.

Keep the twenty frozen misuse neighbors. Add controls for changing an unselected
duty, selecting a role absent on refusal, substituting an equal-typed root,
introducing a new result without consuming its predecessor, and omitting an
exchange-refusal policy. Compare complete contracts and intermediate observations,
not only the final scalar result or number of frees.

## Where the small form stops

Calling `late_ack` after target completion introduces a third live set: target
refusal retains Read<Both>, late refusal retains LateAck, and settlement returns
Settled. A scalar tag alone cannot make those different owners inhabit one
ordinary Core refusal contract. The next comparison must consider explicit
continuations or another separately admitted transport; do not allocate a boxed
outcome solely to make a syntax sketch convenient.

Helpers are an equally important control. If a proposed role transformation hides
exchange/release inside a helper, the Core comparison gets the same helper, and
both sides pay its source, discovery and context costs. Do not compare a short
library call with an artificially expanded Core body. Count failed submissions,
teaching, diagnostics and repairs when the authoring study is eventually run.
The stopped paid cohort is not restarted by this design comparison.

## Relevant prior art and its limits

Gleam's `use` moves the following code into a callback, reducing nesting. It is
a useful precedent for separating concise syntax from explicit control flow;
it does not supply Vive's exact-view or affine-custody obligations.
[Official Gleam tour](https://tour.gleam.run/advanced-features/use/).

Leijen's Koka paper uses row polymorphism to infer and compose effect signatures.
It motivates examining whether information can be preserved without repeating
the entire signature. It does not establish the correctness of an affine result
transformation, and Vive should not import a general effect-row system merely
for this closed experiment.
[Koka: Programming with Row Polymorphic Effect Types](https://arxiv.org/abs/1406.2061).

These are inspirations, not a novelty claim or a dependency choice. The next
decision depends on matched behavior, source cost and agent reliability.

## Bounded selected-role experiment

`role-cases.json` freezes the next internal comparison before implementation.
Select an output-only word buffer on exactly one ordinary exit of the checked
operation. The body can initialize local raw words, exchange with that buffer
under an explicit refusal policy, dispose of the selected buffer and return its
replacement words. Every unselected role is inaccessible to that body and is
forwarded unchanged in its original position. The other exit is an identity
continuation. Generated complete branches must still pass ordinary Core checks.

The twenty neighbors target captured or shadowed duties, the exact root, spent
receipts, hidden literal operands, wrong edges, unconsumed selected backing and
omitted exchange-refusal policy. Returning or reconstructing an untouched role
inside the body is rejected rather than interpreted as another ownership claim.
The complete generated contract must match the existing explicit-branch control.

This is a closed, syntax-independent experiment. It introduces no general row
polymorphism, callback capture, owning Surface body or storable product. A body
that needs a second resource must use a separately reviewed wider profile; the
experiment must not infer permission to access that resource from its type.

## Independent review and next source choice

The optional read-only Claude Opus 5.5 max review recommends **derived explicit
bodies**, with an unbodied ordinary exit forwarded by identity. The selective
role implementation is now finitely qualified, but remains an internal control:
on the current one-duty example it removes only one returned name while adding
a selector. A short source form needs measured savings before adding that rule
to the language. The paid authoring cohort remains stopped.

The review's return-order counterexample reproduced: two raw-word locals change
positional formal order when their final return list is reversed. `ordering.json`
and its fixed positional receiver freeze the required 1020 observation before
repair. Return lists specify live-role membership, so their permutation must not
change the private signature. Preserve existing single-word fixtures with a
deterministic order: incoming roles in provider order, body-local outputs in
first-initialization order, then remaining provider outputs in provider order.
This is an internal layout rule, not a stable public owning ABI.

Also improve internal diagnostics with the branch/action location and explicit
missing/extra names; reject malformed role names through the normal rejection
channel. The reviewer could not inspect the source-forwarding guard, but it was
checked locally: published forwarding already rejects values above 2^32−1 and
booleans, and reserves `surface_export` before emission. Those are not new defects.

Before admitting bodies, add independent positives for unchanged backing and an
extra refusal word, plus negatives for cross-branch locals, arithmetic/comparison
on raw words, domain guards with a live duty and storing the operation outcome.
Track custody-valid intent drift (dropping an expected observation) and provider
drift on identity-forwarded exits separately from type errors. Source maps and
complete derived context must show where the resulting contract changed.

## Explicit-body source probe

`body-candidate.vive` and `body-source.json` freeze five source positives and
26 source-located refusals before parsing/elaboration. They are experimental
inputs, not accepted public Surface programs. A declaration derives its complete
private boundary from one checked operation, then supplies `ok` and/or `err`
bodies. An unbodied exit forwards its entire live set by identity. Written bodies
must return every remaining non-root role; the exact root stays implicit.

The probe reuses ordinary literal/local/tuple punctuation. Its bounded actions
are raw-word initialization, `exchange(data, index, word) else {}`, `drop(role)`
and `return (roles...)`. The empty exchange refusal block explicitly rejoins with
unchanged backing/word; nonempty handlers, nested calls, raw arithmetic, comparison,
domain annotations and stored outcomes are excluded. All authored numeric positions
retain Surface's 0..2^32−1 bound, including exchange indices. Observation can return
a full-width raw Core word; that does not confer Surface numeric operations.

The identity-refusal, explicit-refusal and hexadecimal-literal sources must
elaborate into the existing explicit branch plan and emit identical Core. The
other positives exercise retained backing and a new refusal word. Keep this
probe outside the public module loader until its grammar, context, source maps
and paired references are reviewed together.

The proposed strongest-Core screen exposed an incorrect earlier baseline claim:
this checked storage body cannot omit `drop data`. Actual admission rejects at
`return ok` with `'data' must be vacant`, consistent with `checkReturn` in
`core/Vive/Values/Check.lean`, which requires non-scalar locals to be vacant.
The explicit release therefore remains in both sides. Only admitted shorthand,
such as a single refusal label and an ordinary private name, can shorten the
control; implicit fault disposal does not justify implicit ordinary-return cleanup.

## Direct-continuation alternative

`continuation-source.json` freezes a second source form, now parsed by the experimental probe, with the
same five positive meanings and 26 refusal conditions. A body directly after the
selected call is its success continuation; an optional `else` body handles its
ordinary refusal. Either omitted body forwards that exit by identity. A written
empty body is still an error, not an implicit return. The closing brace terminates
the declaration, as it does for ordinary Surface function bodies.

This removes the outer `ok`/`err` wrapper and trailing declaration semicolon while
retaining complete returned-role lists and explicit exchange refusal. It is not
a stored callback, closure, scalar Result or exception handler. Keep the explicit
form as the control and require identical complete plans, source-located refusals
and generated Core before considering source admission or counting a qualified
alternative. This single-body screen cannot establish the aggregate token gate.
