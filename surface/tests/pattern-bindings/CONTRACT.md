# Refutable scalar bindings: a bounded Surface trial

Status: **informed preimplementation proposal**. These source programs, literal
answers and intended refusals precede compiler work. They are neither current
grammar nor runtime evidence. The mechanism is an ablation of existing explicit
matches; it does not establish the minimum 2× token-efficiency gate.

```vive
Ok(count) := read_count(input) else { return Err(0); }
return Ok(count);
```

The selected payload becomes an ordinary local. Every other alternative follows
the explicit exit body. This removes dummy initialization and success-arm
assignment without choosing a new result carrier or changing error policy.

## Grammar and lexical meaning

The statement is a flat alternative pattern, `:=`, an expression, `else`, and a
block. A pattern is a bare nullary tag or a tag with one or more names/underscores.
There is **no semicolon after the block**. Nested, qualified and annotated patterns
are excluded. Existing nullary match notation applies: `Err`, not `Err()`.

Bare `Err := expression;` without `else` remains an ordinary binding named `Err`.
Constructor names remain contextual; the new syntax does not reserve them as
global keywords. The pattern cannot supply the nominal identity of an otherwise
unresolved RHS constructor.

Check the RHS and fallback in the scope that existed before this statement. After
the selected path succeeds, install its bindings into the **same enclosing
lexical block**, using the exact selected payload types. Existing same-block
duplicate rules apply; an inner block may shadow an outer name. A new name is
unavailable inside its own RHS/fallback, and does not escape its enclosing block.
Underscores discard scalar payloads without removing their validation.

The fallback must structurally leave every path: return, valid enclosing-loop
break/continue, or an if/exhaustive match whose paths all leave. Assignment, an
empty block, and even `while true {}` do not establish this condition. The trial
does not add a bottom type or general termination/divergence analysis. Failure is
`S_CONTROL`, including break/continue without an enclosing loop.

## Admitted values and preserved distinctions

The RHS must already have an exact, closed built-in `Result` or named scalar sum
with at least two alternatives. Every payload of **every** alternative must be a
declared numeric domain or Bool. Match tags and payload arity must agree exactly
with that outcome; names such as `Ok`/`Err` confer no structural equivalence.

The trial refuses one-alternative sums (`S_MATCH`), resources in any alternative
(`S_RESOURCE`), and `VariantCall`-backed sums even when copyable
(`S_UNSUPPORTED`). Borrowed roots/children, records, nested outcomes and generic
patterns are not introduced. Existing declaration or ownership checks may reject
such programs before the candidate-specific rule; the rejection packet labels
those cases rather than claiming isolated runtime coverage.

Evaluation and guards retain existing meaning. Evaluate the RHS once. Validate
the **produced alternative's payloads**, including discarded/mismatching payloads,
before handling its branch. Never inspect vacant payload slots belonging to
other alternatives. A nullary `Read.Err` has no provider payload. Error zero,
successful zero, false Bool and domain trap remain distinct. Copying/extracting
scalar values does not transfer an owner, loan or pending duty.

The pure corpus's input guards and Source-helper range trap do **not** qualify
malformed Core-provider returns or observable call counts. Those are separately
required integration gates in `cases.json`.

## Checked normalization and implementation obligations

Check lexical semantics first, then normalize to the existing checked match:
an empty selected arm carrying the selected Binding identities, and one checked
fallback arm for every other alternative. Clone **raw, untyped syntax** before
checking each fallback arm. Do not clone a checked Binding, inferred Type or
provider plan: outer references must resolve to their existing identities, while
new fallback locals receive fresh identities in each clone.

Before allocating clones, enforce a cumulative limit of **8192 generated syntax
nodes across the checked program**. Nested multi-alternative fallbacks cannot
reset the budget per branch or function. Reject excess with `S_LIMIT`; do not
rely on later emitter limits to prevent expansion. `rejections.json` includes
fourteen nested three-alternative guards with at least 16383 generated guards.

The selected arm is the only continuing predecessor. Existing emitters allocate
all checked function bindings before emitting statements, so later uses can refer
to its initialized slots. Existing ownership analysis must see the normalized
match and terminal fallback paths. There is no new allocation/carrier requirement,
but identical native instructions, eliminated physical initialization and zero
runtime overhead are **unmeasured hypotheses**, not guarantees.

Inference and module walkers must reach RHS/fallback syntax before normalization,
without interpreting pattern tags as ordinary function names. Preserve closed
API/fingerprints, source maps, context and provider-aware edit freshness.

For this first profile, a candidate plus **any `using` failure-scope statement
anywhere in the checked Source graph**, even an unrelated function/module, refuses
`S_SCOPE` at the candidate. Existing failure-scope expansion erases bindings and
rechecks matches; admitting this combination now would lose the outward lexical
scope. Ordinary retained-owner functions and explicit owner matches remain
checked. This limit concerns failure-scope statements, not the `using` token in a
resource finalizer declaration.

## Independent packet and qualification order

`program.vive` contains two dispatchers, `run` and `control`, with identical
signatures. Ten private behavior/control pairs cover built-in Result, named tags,
two ordered scalar payloads, prebinding shadowing, snapshots, break, continue,
nullary selection, discard and sequential bindings. The control treatment uses
existing explicit matches. Both treatments share pure helpers; neither is an
independent algorithm, and inline/shared are emission strategies.

`cases.json` freezes **43 literal histories**: 30 ordinary successes, one
Source-helper domain trap and twelve public-entry guard refusals. Each row supplies
eight unsigned transport words, one candidate/control entry pair and the same
literal `{ok, words, fault}` result. Named Read/Pair tags follow declaration order;
the private built-in Result retains its separate existing tag convention. Four
additional source controls qualify admission only, including an uncalled retained
owner helper and fresh locals in multiple fallback clones.

`rejections.json` freezes 28 intended refusals, including real-provider and
failure-scope fixtures. No Source/parser/Core/native execution or tokenizer was
used to produce these answers. First review/freeze this packet; then implement;
then exercise real Source → checked Core → Reference/native behavior and exact
refusals. Keep failed attempts and later fixture corrections separate. Provider
traces, produced-invalid payloads, module/tool/edit controls and fair cost
measurement remain required follow-ups, not implied passes.

## Prior art and decision limits

Rust's local pattern declarations and let-else provide related lexical binding
and terminal-fallback behavior; Rust requires a diverging else and uses a trailing
semicolon. Vive's first trial instead uses its existing structural exit checks
and block-statement punctuation. See the [Rust Reference](https://doc.rust-lang.org/stable/reference/statements.html#let-statements)
and [RFC 3137](https://rust-lang.github.io/rfcs/3137-let-else.html).

Swift's guard makes successful bindings available afterward and requires the
else path to leave the enclosing scope. This trial likewise keeps prebinding and
continuation scope explicit, while accepting only its bounded scalar outcomes.
See [Swift early exit](https://docs.swift.org/swift-book/LanguageGuide/ControlFlow.html#Early-Exit).
This is prior art, not a novelty claim.

Match expressions would also remove temporary assignments, but require new
expression-block typing and branch-value unification. Extending `?` would hide the
explicit error conversion used here and widen existing exact-error Result rules.
Neither alternative is silently included. Preserve recovered SX-03 duty-bearing
outcomes and revisit owners/views only with independent custody histories.
